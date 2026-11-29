import TaxLaw.FunctionalCurrency
namespace TaxLaw.Overseas
open Lean SourceReading

-- §§970–71, a grandfathered foreign company, distinct from a domestic DISC.
structure ExportTrade where
  cfc : Bool
  qualifiedBeforeOctober1971Cutoff : Bool
  longestFailureRunSince : Nat
  grossThreeYears : Nat
  foreignSource : Nat
  withExportTrade : Nat
  fromUSAgriculture : Nat
def oldEligible (t : ExportTrade) :=
  t.cfc && t.qualifiedBeforeOctober1971Cutoff && t.longestFailureRunSince < 3 &&
     t.grossThreeYears > 0 && t.foreignSource*10 ≥ 9*t.grossThreeYears &&
    (t.withExportTrade*4 ≥ 3*t.grossThreeYears || t.fromUSAgriculture*2 ≥ t.grossThreeYears)
def oldExporter : Article "US:971" :=
  ⟨direct (fun x : ExportTrade => x.foreignSource ≤ x.grossThreeYears &&
      x.fromUSAgriculture ≤ x.withExportTrade && x.withExportTrade ≤ x.grossThreeYears)
    oldEligible⟩
def permittedCut (fbc total promotion receipts openingNet closingNet : Nat) :=
  min fbc (min (DRD.ratio 3 2 promotion) (min (DRD.ratio 1 10 receipts)
        (DRD.ratio fbc total (closingNet-openingNet))))
def oldReduction : Article "US:970" :=
  ⟨direct (fun t : ExportTrade × Nat × Nat × Nat × Nat × Nat × Nat =>
             oldEligible t.1 && t.2.1 ≤ t.2.2.1)
    (fun (_,a,b,c,d,e,f) => permittedCut a b c d e f)⟩
theorem old_ends (t : ExportTrade) (h : t.longestFailureRunSince ≥ 3) :
    oldEligible t = false := by simp [oldEligible,show ¬t.longestFailureRunSince < 3 by omega]

structure ExportProperty where
  usMadeByNonDISC : Bool
  ordinarySupplyOverseas : Bool
  value : Nat
  appraisedImports : Nat
  controlledLeaseIntangibleEmbargoSoftwoodOrShortage : Bool
  depletable : Bool
  primaryOilGasCoalUranium : Bool
  manufacturingValue : Nat
  deriving Repr, ToJson, FromJson
def exported (x : ExportProperty) :=
  x.usMadeByNonDISC && x.ordinarySupplyOverseas && x.value > 0 && x.appraisedImports*2 ≤ x.value &&
     !x.controlledLeaseIntangibleEmbargoSoftwoodOrShortage &&
     (!x.depletable || (!x.primaryOilGasCoalUranium && 2*x.manufacturingValue ≥ x.value))
def exportSales : Article "US:993" := ⟨direct (fun _ => true) exported⟩

-- Upper limit for a related export-property sale before other
-- limitation rules or optional methods. Combined taxable income positive.
def intercompany (receipts combined promotion after482 : Nat) :=
  max after482 (max (DRD.ratio 1 100 (4*receipts+10*promotion))
                    (DRD.ratio 1 100 (50*combined+10*promotion)))
def pricing : Article "US:994" :=
  ⟨direct (fun v : ExportProperty × Bool × Nat × Nat × Nat × Nat =>
           exported v.1 && v.2.1)
    (fun (_,_,q,w,e,r) => intercompany q w e r)⟩
theorem no_waiver (t : ExportProperty) (heavy : 2*t.appraisedImports > t.value) :
    exported t = false := by simp [exported,show ¬t.appraisedImports*2 ≤ t.value by omega]
end TaxLaw.Overseas
