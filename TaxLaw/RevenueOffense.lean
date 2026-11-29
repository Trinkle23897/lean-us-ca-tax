import TaxLaw.CollectionDamages
namespace TaxLaw.TraderRights
open SourceReading Procedure Merchants
structure FalseReport where
  required : Bool
  falseOrFraudulentWithIntent : Bool
  willfullyAssistedMaterialFalseOrFraudulentDocument : Bool
  filerKnewOrConsented : Bool
def reportingOffense : Article "CA:7152" :=
  ⟨direct (fun q : FalseReport => (q.required && q.falseOrFraudulentWithIntent) ||
       q.willfullyAssistedMaterialFalseOrFraudulentDocument) (fun _ => "Misdemeanor under 7153")⟩
def misdemeanor : Article "CA:7153" :=
  ⟨direct (fun violated_otherwiseProvided : Bool × Bool =>
     violated_otherwiseProvided.1 && !violated_otherwiseProvided.2)
    (fun _ => ("Per offense, fine or county jail or both",1000,5000,12))⟩
-- Amounts in chronological consecutive calendar months, including zero
-- for every intervening month. Zero padding beyond the known span.
def aggregate (amounts : List Nat) (first : Nat) := ((amounts.drop first).take 12).sum
def felony (intentionalViolation : Bool) (amounts : List Nat) :=
  intentionalViolation && (List.range amounts.length).any (fun i => aggregate amounts i ≥ 2500000)
def exceeds : Article "CA:7153.5" :=
  ⟨direct (fun q : Bool × List Nat => felony q.1 q.2)
    (fun _ => ("Felony fine or prison months or both",5000,20000,[16,24,36]))⟩
theorem rolling_proof (intent : Bool) (amounts : List Nat) :
    felony intent amounts = true ↔ intent = true ∧
      ∃ i < amounts.length, 2500000 ≤ ((amounts.drop i).take 12).sum := by
  simp [felony,aggregate,List.any_eq_true]
structure Suppression where
  statutoryItemInState : Bool
  purchaseInstallOrUseWithIntent : Bool
  listedCommercialActKnowingSolePurpose : Bool
  corporatePossessionOnlyToCombatAbuse : Bool
  numberUnderB2 : Nat
  actuallyUsed : Bool
  resultingTaxesPenaltiesInterest : Nat
def forbiddenDevice : Article "CA:7153.6" :=
  ⟨direct Suppression.statutoryItemInState (fun q =>
     (q.purchaseInstallOrUseWithIntent,if q.listedCommercialActKnowingSolePurpose &&
         !q.corporatePossessionOnlyToCombatAbuse then some (if q.numberUnderB2 ≤ 3 then 5000 else 10000) else none,
      if q.actuallyUsed then q.resultingTaxesPenaltiesInterest else 0,
      "Other prosecution preserved. Subdivision (b) allows jail or fine or both."))⟩
def penalTime : Article "CA:7154" :=
  ⟨onFacts (fun commission_discovery : Date × Date =>
    later (months commission_discovery.1 60) (some (months commission_discovery.2 24)))⟩
structure MissingPermit where
  knowingEvasiveFailureByFirstReturnDue : Bool
  totalMeasureCents : Nat
  monthsInCAAsSellerWithout : Nat
  taxDueWithout : Nat
  vehicleVesselAircraftAlreadySubject6485_1Or6514_1 : Nat
def missingLicense : Article "CA:7155" :=
  ⟨direct (fun q : MissingPermit => q.knowingEvasiveFailureByFirstReturnDue &&
    q.totalMeasureCents > 100000*q.monthsInCAAsSellerWithout)
   (fun q => nearest (q.taxDueWithout-q.vehicleVesselAircraftAlreadySubject6485_1Or6514_1) 50)⟩
structure Restitution where
  actionDay : Date
  appearsInRecords : Date
  restitutionOrder : Bool
  courtCriminalAmountsDueToBoard : Nat
  accrued : Nat
  satisfied : Nat
  otherwiseApplicableBP : Nat
  adjustedBP : Nat
def courtDebt : Article "CA:7157" :=
  ⟨direct (fun q : Restitution => q.actionDay.stamp ≥ 20120101)
      (fun q => (if q.restitutionOrder then some q.appearsInRecords else none,
         max q.otherwiseApplicableBP q.adjustedBP, q.courtCriminalAmountsDueToBoard+q.accrued-q.satisfied,
         "No credit or refund. No chapter 6 limits. Lien until fully paid, may accrue interest from record date."))⟩
def preclusion : Article "CA:7176" :=
  ⟨onFacts (fun prior_current_otherRequirements : Date × Date × Bool =>
    quarterEnd prior_current_otherRequirements.1 == quarterEnd prior_current_otherRequirements.2.1 &&
      prior_current_otherRequirements.2.2)⟩
end TaxLaw.TraderRights
