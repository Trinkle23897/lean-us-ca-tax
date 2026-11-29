import TaxLaw.DrawbackClaims
namespace TaxLaw.DrinkTaxes
open SourceReading Procedure Merchants Lean
structure Bonds where
 categoryBeerOrNonindustrialWineOrDistillate : Bool
 ordinarySmallPaymentPeriodAfterException : Bool
 furnishedOperation : Bool
 furnishedWithdrawal : Bool
 approvedUnit : Bool
 expresslyAuthorized5214or7510 : Bool
 taxOnWithdrawalPaid : Bool
 proprietorExport : Bool
 separateExportCover : Bool
def deemed (q : Bonds) :=
 q.categoryBeerOrNonindustrialWineOrDistillate && q.ordinarySmallPaymentPeriodAfterException
def hasCover (q : Bonds) := deemed q || q.approvedUnit || q.furnishedOperation
def withdrawal (q : Bonds) := deemed q || q.furnishedWithdrawal || q.approvedUnit ||
 q.expresslyAuthorized5214or7510 || q.taxOnWithdrawalPaid
def foreignWithdrawal (q : Bonds) :=
 q.taxOnWithdrawalPaid || q.separateExportCover || (q.proprietorExport && hasCover q)
theorem protected_period (q : Bonds) (h : deemed q) : hasCover q ∧ withdrawal q := by
  simp [hasCover,withdrawal,h]
structure Licensing where
  qualifiedPremises : Bool
  registrationAndEveryAddedOperationNotified : Bool
  subjectToBasicFAA : Bool
  hasBasicFAA : Bool
  holdsSeparateTaxPermit : Bool
  governmentExemptionD2 : Bool
def permit (q : Licensing) := q.qualifiedPremises && q.registrationAndEveryAddedOperationNotified &&
  if q.subjectToBasicFAA then q.hasBasicFAA else q.holdsSeparateTaxPermit || q.governmentExemptionD2
def limitedFuel (exclusivelyFuel : Bool) (annualPG : Nat) := exclusivelyFuel && annualPG≤10000
def decisionClock (receipt : Bool) (notice? : Option (Nat × Bool)) :=
 let normal := notice?.filter (fun n => n.1≤15)
 match normal with
 | none => if receipt then some 60 else none
 | some (day,complete) => if complete then some (day+45) else none
theorem short_clock (days : Nat) (e : Bool) (n : Option (Nat × Bool)) (h : decisionClock e n = some days) :
   days≤60 := by
  cases n <;> unfold decisionClock at h <;> simp [Option.filter] at h <;> grind
def fuelPermit (x : Bool × Nat × Bool × Bool × Option (Nat × Bool) × Nat × Bool) :=
 let (onlyFuel,pg,firstOrAmended,receipt,notice,elapsedFromEffectiveReceipt,noTimelyDecisionNotice) := x
 let qualified := limitedFuel onlyFuel pg
 let clock := if qualified && firstOrAmended then decisionClock receipt notice else none
 (qualified,clock,clock.any (fun deadline => elapsedFromEffectiveReceipt>deadline && noTimelyDecisionNotice))
def expected (rule : String) := Construction.binds rule
def plantScope : Article "US:5171" :=
  ⟨onFacts permit⟩
def registrationInfo : Article "US:5172" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
   let (applicantAndInterests,listedOperationsAndPremises,allRegulatoryInformation) := q
   applicantAndInterests && listedOperationsAndPremises && allRegulatoryInformation)⟩
def coveredOperations : Article "US:5173" :=
  ⟨onFacts (fun q : Bonds => (hasCover q,withdrawal q))⟩
def exports : Article "US:5175" :=
  ⟨onFacts foreignWithdrawal⟩
def renewal : Article "US:5176" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (suretyInsolventOrRemoved,otherReplacementRequired,operationBondMissing,notImmediatelyWithdrawnAndPaid) := q
    (suretyInsolventOrRemoved || otherReplacementRequired,operationBondMissing && notImmediatelyWithdrawnAndPaid))⟩
def bondStandards : Article "US:5177" :=
  ⟨onFacts deemed⟩
def plantPremises : Article "US:5178" :=
  ⟨expected "Premises must conform to registered description and applicable requirements, subject to statutory exceptions."⟩
def registrationTrigger : Article "US:5179" :=
  ⟨direct (fun q : Bool × Bool => q.1 && q.2)
   (fun (_possessorCustodianOrControllerOfInstalledEquipment,_coveredUseOrIntent) => "Immediate written registration required.")⟩
def display : Article "US:5180" :=
  ⟨expected "Display required name and operations sign conspicuously outside place of business."⟩
def smallFuel : Article "US:5181" :=
  ⟨onFacts fuelPermit⟩
def dealerReferral : Article "US:5182" :=
  ⟨onFacts (fun retail : Bool => if retail then 5122 else 5121)⟩
def smallBond : Article "US:5551" :=
  ⟨onFacts deemed⟩
end TaxLaw.DrinkTaxes
