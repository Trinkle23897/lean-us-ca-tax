import TaxLaw.CheckCorporateRetailFindings
import TaxLaw.CheckCorporateSalesDates
import TaxLaw.WhereVehicleTaxIsDue

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck
open California (Date)
open RetailTransactionsLaw
open Transport (Asset Transaction)

/-- Penal Code §18.5 limits a one-year county-jail term in 2025. -/
structure Violation6263 where
  statutoryMisdemeanor : LabelOffense
  maximumDaysUnderPenalCode18point5 : Nat
  deriving Repr, ToJson, DecidableEq

def emissionsLimits (a : LabelAction) :=
  (misdemeanor a).map fun m => Violation6263.mk m 364

def ForbiddenLabelAct : LabelAction → Prop
  | .installEmissions m a => ¬m ∧ ¬a
  | .removeAlterDefaceObscureDestroy target => target
  | .other => False

def MisdemeanorTerms (a : LabelAction) (v : Option Violation6263) :=
  (ForbiddenLabelAct a ∧ v = some ⟨⟨5000,1,true⟩,364⟩) ∨
    (¬ForbiddenLabelAct a ∧ v = none)

theorem misdemeanor_and_jail_limit (a : LabelAction) (v : Option Violation6263) :
    some (emissionsLimits a) = some v ↔ MisdemeanorTerms a v := by
  have e := (misdemeanor_conditions a _).mp rfl
  unfold emissionsLimits
  rw [e]
  cases a with
  | installEmissions m i =>
      cases m <;> cases i <;> simp [MisdemeanorTerms,ForbiddenLabelAct,eq_comm]
  | removeAlterDefaceObscureDestroy s =>
      cases s <;> simp [MisdemeanorTerms,ForbiddenLabelAct,eq_comm]
  | other => simp [MisdemeanorTerms,ForbiddenLabelAct,eq_comm]

def emissionLiability := established "Label and authorization record"
  misdemeanor_and_jail_limit (.installEmissions false false)
def roadClass := established "Vehicle Code category" vehicle_includes_off_highway ⟨false,true⟩
def vesselClass := established "Design, length and joint sale" water_class_and_components (sailCraft 96)
def airClass := established "Aircraft statutory category" flight_scope ⟨true,false⟩
def titleSeller := established "Retail transaction, license and notice" selling_party dealerTransfer
def registeredGross := established "License and sale form" (sales_only_conditions true) privateVehicle
def craftGross := established "Seller class and broker" (sales_only_conditions false) (privateBoat true)

/-- §6284 protects the obligations of a person in any of the listed
    lines of business. The protected duty does not depend on the
    seller operating in the same line as the exempt transfer. -/
inductive ProductLine where
  | vehicles | mobilehomes | commercialCoaches | vessels | aircraft | other
  deriving Repr, ToJson, FromJson, DecidableEq

def permitRetained (lines : List ProductLine) := lines.any (· != .other)

theorem any_transport_business (lines : List ProductLine) (retained : Bool) :
    some (permitRetained lines) = some retained ↔
      (retained ↔ ∃ k ∈ lines, k ∈ [ProductLine.vehicles,.mobilehomes,.commercialCoaches,.vessels,.aircraft]) := by
  have classes (k : ProductLine) : k ≠ .other ↔
      k ∈ [ProductLine.vehicles,.mobilehomes,.commercialCoaches,.vessels,.aircraft] := by cases k <;> simp
  simp only [←classes]
  simp [permitRetained]
  grind

def noPermitWaiver := established "Retail business lines" any_transport_business [.vessels]

structure Buyout where
  vehicleAcquiredAtExpirationOrTerminationFromLessor372 : Bool
  acquiredTitle : Date
  transferredTitleToThirdParty : Option Date
  transferredRegistrationToSameThirdParty : Option Date
  usedByLesseeAfterEndBeforeResale : Bool
  otherEvidenceNotForResaleBeforeUse : Bool
  deriving Repr, ToJson, FromJson

def promptTransfer (acquired : Date) (transferred : Option Date) :=
  transferred.any fun d => civilDay acquired ≤ civilDay d && civilDay d ≤ civilDay acquired + 10

def WithinTen (acquired : Date) (transferred : Option Date) :=
  ∃ d, transferred = some d ∧ civilDay acquired ≤ civilDay d ∧ civilDay d - civilDay acquired ≤ 10

theorem elapsed_ten (a : Date) (ds : Option Date) :
    promptTransfer a ds ↔ WithinTen a ds := by
  cases ds <;> simp [promptTransfer,WithinTen]
  grind

structure LeaseResale where
  presumedInitially : Bool
  presumptionSurvives : Bool
  ownUseExemptByThisSection : Bool
  deriving Repr, ToJson, DecidableEq

def validBuyout (x : Buyout) :=
  x.acquiredTitle.valid && x.transferredTitleToThirdParty.all Date.valid &&
    x.transferredRegistrationToSameThirdParty.all Date.valid

def buyout6277 (x : Buyout) : Option LeaseResale :=
  if !validBuyout x then none else
    let applies := x.vehicleAcquiredAtExpirationOrTerminationFromLessor372 &&
      promptTransfer x.acquiredTitle x.transferredTitleToThirdParty &&
      promptTransfer x.acquiredTitle x.transferredRegistrationToSameThirdParty
    some ⟨applies,applies && !x.usedByLesseeAfterEndBeforeResale &&
           !x.otherEvidenceNotForResaleBeforeUse,false⟩

def TenDayTransfer (x : Buyout) (r : LeaseResale) :=
  validBuyout x ∧
    (r.presumedInitially ↔ x.vehicleAcquiredAtExpirationOrTerminationFromLessor372 ∧
     WithinTen x.acquiredTitle x.transferredRegistrationToSameThirdParty ∧
     WithinTen x.acquiredTitle x.transferredTitleToThirdParty) ∧
    (r.presumptionSurvives ↔ r.presumedInitially ∧
       ¬(x.usedByLesseeAfterEndBeforeResale ∨ x.otherEvidenceNotForResaleBeforeUse)) ∧
    ¬r.ownUseExemptByThisSection

theorem both_transfers_and_rebuttal (x : Buyout) (r : LeaseResale) :
    buyout6277 x = some r ↔ TenDayTransfer x r := by
  rcases r with ⟨i,b,u⟩
  simp [buyout6277,TenDayTransfer,←elapsed_ten]
  grind

def buyoutExample : Buyout := ⟨true,⟨2025,1,22⟩,some ⟨2025,2,1⟩,some ⟨2025,2,1⟩,false,false⟩
def endOfLease := established "Valid transfer dates" both_transfers_and_rebuttal buyoutExample

theorem eleventh_day_or_early_use :
    buyout6277 buyoutExample = some ⟨true,true,false⟩ ∧
    buyout6277 {buyoutExample with transferredRegistrationToSameThirdParty := some ⟨2025,2,2⟩} =
      some ⟨false,false,false⟩ ∧
    buyout6277 {buyoutExample with usedByLesseeAfterEndBeforeResale := true} =
      some ⟨true,false,false⟩ := by decide +kernel

end TaxLaw.CheckCorporate
