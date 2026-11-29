import TaxLaw.ReportingIncome
namespace TaxLaw.ReturnsData
open SourceReading Procedure Merchants Lean
structure Parallel where
  payment : Aggregate
  requiredStateCopy : Bool
  allocatedByNonExemptCorporation : Bool
  ftbCallsForAllPatrons : Bool
  qualifiedDividendOrNomineeFederalExemptCaliforniaNot : Bool
  receiverExempt18639 : Bool
  stateInterestExcluded : Bool
  deriving Repr,ToJson,FromJson
def patron (p : Parallel) :=
  p.payment.source==.patronage && p.allocatedByNonExemptCorporation &&
   (p.ftbCallsForAllPatrons || p.payment.reportingUnitDollars≥100)
def extraInterest (p : Parallel) :=
  (p.payment.source==.dividend || p.payment.source==.interest) &&
    p.qualifiedDividendOrNomineeFederalExemptCaliforniaNot && !p.receiverExempt18639 &&
    p.payment.reportingUnitDollars≥10
def allocate : Article "CA:18640" := ⟨onFacts patron⟩
def extra : Article "CA:18639" := ⟨onFacts extraInterest⟩
def duplicate (p : Parallel) :=
  let a := p.payment
  incorporated ⟨parent a.source,basic a,false,a.source==.directResale,p.stateInterestExcluded,p.requiredStateCopy,true⟩
theorem not_resale_copy (p : Parallel) (s : p.payment.source = .directResale) :
    duplicate p = false := by simp [duplicate,incorporated,s]
structure Results where
  plainFederalThreshold : Nat
  federalThroughThisPath : Bool
  ftbRequiresFederalCopyHere : Bool
  stateAlsoNamesPatron : Bool
  specialStateInterest : Bool
  deriving Repr,DecidableEq,ToJson
def annualIncome (p : Parallel) : Except String Results := do
  let a := p.payment
  if a.paymentYear != 2025 || (p.qualifiedDividendOrNomineeFederalExemptCaliforniaNot && p.stateInterestExcluded) then
    throw "2025 comparison only. Check classifications, extensions, regulations and any other reporting channels."
  return ⟨amountRequired a.paymentYear a.source,basic a,duplicate p,patron p,extraInterest p⟩
def reportAt (kind : Source) (n : Nat) : Parallel :=
  ⟨⟨kind,2025,true,n,false,false⟩,true,true,false,false,false,false⟩
structure Cash where
  businessReceipt : Bool
  relatedCoveredCash : Nat
  recognizedTitle31Duplicate : Bool
  exceptedInstitution : Bool
  whollyAbroadNotBroughtInByRegulation : Bool
def cashReport (x : Cash) :=
  x.businessReceipt && x.relatedCoveredCash>10000 && !x.recognizedTitle31Duplicate &&
     !x.exceptedInstitution && !x.whollyAbroadNotBroughtInByRegulation
def cashReceived : Article "US:6050I" := ⟨onFacts cashReport⟩
def cashier : Article "CA:18631.7" :=
  ⟨direct (fun q : Nat × Nat => q.2>10000)
      (fun (year,_samePayeeExcludingPayrollGovernmentAndOneParty) =>
        California.Statute.plusDays 90 ⟨year,12,31⟩)⟩
end TaxLaw.ReturnsData
