import TaxLaw.TrustRecipients
import TaxLaw.IntegrationChecks
namespace TaxLaw.ReturnsData
open SourceReading Procedure Merchants Lean
structure Closing where
  base : Personal.Input
  sale : Home.Sale
  otherwiseCoveredAllSellersAndSameGrossNoOtherReportOverride : Bool
  timelyAcceptableWrittenPrincipalFullExclusionAndOtherAssurances : Bool
  marriageAssured : Bool
  caCopyOrdered : Bool
  deriving Repr,ToJson,FromJson
def exemptClosing (gross : Nat) (accepted married : Bool) :=
  accepted && gross ≤ (if married then 500000 else 250000)
def reporting : Article "US:6045" :=
  ⟨onFacts (fun q : Nat × Bool × Bool => !exemptClosing q.1 q.2.1 q.2.2)⟩
theorem above_residence (price : Nat) (high : price>500000) (married accepted : Bool) :
    exemptClosing price accepted married = false := by cases married <;> simp [exemptClosing] <;> omega
structure ClosedSale where
  gross : Nat
  required1099S : Bool
  requiredStateCopyHere : Bool
  realizedUSGain : Nat
  recognizedUS : Nat
  recognizedCA : Nat
  usTax : Int
  stateTax : Int
  deriving Repr,DecidableEq,ToJson
def legalClosing (a : Closing) : Except String ClosedSale := do
  let (g,x) ← Home.includeSale a.base a.sale
  let ok := a.timelyAcceptableWrittenPrincipalFullExclusionAndOtherAssurances
  let h := a.base.base.household.filing
  if !a.otherwiseCoveredAllSellersAndSameGrossNoOtherReportOverride ||
      (ok && (g.federal.recognized>0 || Home.nonqualified a.sale.periods>0 || g.federal.limit==0)) ||
      (a.marriageAssured && (!ok || !(h==.mfj || h==.mfs))) then
    throw "Review certification of principal home, no nonqualified use, full exclusion and marriage."
  let y ← Personal.calculate x
  let need := !exemptClosing a.sale.grossProceeds ok a.marriageAssured
  let c := incorporated ⟨"6045",need,false,false,false,a.caCopyOrdered,true⟩
  return ⟨a.sale.grossProceeds,need,c,g.federal.gain,g.federal.recognized,g.california.recognized,
    y.federal.line.netTax,y.california.netTax⟩
def agentSale (price : Nat) (certified : Bool) : Closing :=
  let s : Home.Sale := { Cases.principalDwelling with
    acquired := ⟨2023,7,1⟩,ownedInWindow := 24,head := ⟨24,24,false,0,36,0,.none⟩,
    periods := ⟨731,0,0,0,0⟩,grossProceeds := price,
    federal := ⟨100000,0⟩,state := ⟨100000,0⟩ }
  ⟨Cases.baseline,s,true,certified,false,true⟩
def brokerTransfer : Article "US:6045A" :=
  ⟨direct (fun q : Bool × Date × Option Date => q.1)
    (fun (_coveredInTransferorHandsToBroker,d,prescribed) => prescribed.getD (California.Statute.plusDays 15 d))⟩
def issuerDue (event : Date) :=
  let finish : Date := ⟨event.year+1,1,15⟩
  let d := California.Statute.plusDays 45 event
  (if d.stamp<finish.stamp then d else finish,finish)
def basisNotice : Article "US:6045B" :=
  ⟨direct (fun q : Bool × Date × Date × Bool => q.1 && q.2.1.stamp≥q.2.2.1.stamp && !q.2.2.2)
    (fun (_specifiedBasisAction,day,_securityEffective,_waivedOnPublication) => issuerDue day)⟩
theorem shortened_year_end (d : Date) :
    (issuerDue d).1.stamp ≤ (issuerDue d).2.stamp := by simp only [issuerDue]; split <;> omega
end TaxLaw.ReturnsData
