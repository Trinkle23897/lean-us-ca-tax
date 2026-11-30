import TaxLaw.DeductibleExpenses
import TaxLaw.MovingFlow

namespace TaxLaw.IncomeDeductionsLaw
open Lean

inductive Area where
  | stateOrDC | usPossession | foreign
  deriving Repr, DecidableEq, ToJson, FromJson

inductive NewWork where
  | employee | soleUnincorporatedOwnerPerformingServices | activeBusinessPartner | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure MovePurpose where
  commencingAtNewPrincipalWorkplace : Bool
  job : NewWork
  newWork : Area
  formerWork : Area
  formerHome : Area
  newHome : Area
  bonaFideRetirement : Bool
  survivingSpouseOrDependent : Bool
  sharedFormerHomeAtDeath : Bool
  /-- For a survivor, formerWork is the decedent's principal workplace at death. -/
  deathAndStart : Option (California.Date × California.Date)
  activeDutyUSMilitary : Bool
  orderAndPermanentChangeOfStation : Bool
  spouseOrDependentDifferentRouteWithExpensesFurnished : Bool
  nonmilitaryIntelligenceEmployeeOrAppointeeRequiredToRelocate : Bool
  deriving Repr, ToJson, FromJson

def retiringFromAbroad (r : MovePurpose) :=
  r.bonaFideRetirement && r.formerHome == .foreign && r.formerWork == .foreign && r.newHome != .foreign
def survivorFromAbroad (r : MovePurpose) :=
  r.survivingSpouseOrDependent && r.sharedFormerHomeAtDeath && r.formerHome == .foreign &&
    r.formerWork == .foreign && r.newHome != .foreign &&
    r.deathAndStart.any (fun (death,start) => death.valid && start.valid && ISO.within death 6 start)
def classifiedMove (r : MovePurpose) : Relocate.Event :=
  if r.activeDutyUSMilitary && r.orderAndPermanentChangeOfStation then
    if r.spouseOrDependentDifferentRouteWithExpensesFurnished then .authorizedSpouseOrDependentPCS
    else .activeDutyPCS
  else if retiringFromAbroad r then .retireeFromAbroad
  else if survivorFromAbroad r then .survivorReturnFromAbroadWithinSixMonths
  else if r.commencingAtNewPrincipalWorkplace && r.job != .other then .newWork
  else .other

-- Pub. L. 119-21 §70113. The new intelligence-community exception
-- begins after 2025. It cannot create a military move for either 2025 return.
def intelligenceException (r : MovePurpose) (year : Nat) :=
  year > 2025 && r.nonmilitaryIntelligenceEmployeeOrAppointeeRequiredToRelocate &&
    !r.activeDutyUSMilitary
theorem intelligence_start (r : MovePurpose) :
    intelligenceException r 2025 = false ∧
    (intelligenceException r 2026 ↔
      r.nonmilitaryIntelligenceEmployeeOrAppointeeRequiredToRelocate ∧ ¬ r.activeDutyUSMilitary) := by
  simp [intelligenceException]

inductive MovedItem where
  | freight | qualifyingInTransitStorage | travelOrLodging | meal
  | freightToOrFromForeignStorage | storageWhileForeignPrincipalWorkplace | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure MoveReceipt where
  item : MovedItem
  taxpayer : Bool
  householdMember : Bool
  bothPrincipalAbodes : Bool
  reasonableThisYearBetweenResidences : Bool
  amount : Nat
  deriving Repr, ToJson, FromJson

def personAndCost (c : MoveReceipt) :=
  c.reasonableThisYearBetweenResidences && (c.taxpayer || (c.householdMember && c.bothPrincipalAbodes))
def byItem (items : List MoveReceipt) (kind : MovedItem) :=
  (items.map fun c => if personAndCost c && c.item == kind then c.amount else 0).sum
def abroad (r : MovePurpose) :=
  r.newWork == .foreign && classifiedMove r != .retireeFromAbroad &&
    classifiedMove r != .survivorReturnFromAbroadWithinSixMonths && classifiedMove r != .other

-- Whole miles on the commonly travelled routes. The absence of an old
-- workplace is distinct from a missing list of routes to that workplace.
def shortest : List Nat → Option Nat
  | [] => none
  | first::others => some (others.foldl min first)

structure MoveRecord where
  purpose : MovePurpose
  citizenOrResident : Bool
  oldRoutes : Option (List Nat)
  newRoutes : List Nat
  head : Relocate.Test
  jointSpouse : Option Relocate.Test
  timePossibleAtExtendedDueDateAndElection : Bool
  receiptsNetOfGovernmentBenefits : List MoveReceipt
  otherReimbursement : Nat
  portionExcludableIfQualified : Nat
  militaryBenefitsInKind : Nat
  militaryAllowance : Nat
  actualExpensesAgainstAllowance : Nat
  previouslyDeductedByElection : Nat
  firstSubsequentYearTimeFailsAtClose : Bool
  deriving Repr, ToJson, FromJson

def militaryBenefits (m : MoveRecord) :=
  m.militaryBenefitsInKind + min m.militaryAllowance m.actualExpensesAgainstAllowance

def expenseMove (m : MoveRecord) : Relocate.Move :=
  let foreign := abroad m.purpose
  let costs := byItem m.receiptsNetOfGovernmentBenefits
  let extra := if foreign then costs .freightToOrFromForeignStorage +
    costs .storageWhileForeignPrincipalWorkplace else 0
  ⟨classifiedMove m.purpose,foreign,m.citizenOrResident,
   (m.oldRoutes.bind shortest).getD 0,(shortest m.newRoutes).getD 0,m.head,m.jointSpouse,
   m.timePossibleAtExtendedDueDateAndElection,costs .freight+extra,
   costs .qualifyingInTransitStorage,costs .travelOrLodging,m.otherReimbursement,
   m.portionExcludableIfQualified⟩

def documentedMove (m : MoveRecord) :=
  let military := Relocate.military (expenseMove m)
  Relocate.clean (expenseMove m) &&
    (military || (!m.newRoutes.isEmpty && m.oldRoutes.all (!·.isEmpty))) &&
    (military || (m.militaryBenefitsInKind == 0 && m.militaryAllowance == 0)) &&
    (!m.purpose.survivingSpouseOrDependent ||
      m.purpose.deathAndStart.any fun (d,s) => d.valid && s.valid &&
        d.stamp ≤ s.stamp && (ISO.afterMonths d 6).valid)

theorem inserting_a_meal (m : MoveRecord) (c : MoveReceipt) (meal : c.item = .meal) :
    expenseMove {m with receiptsNetOfGovernmentBenefits := c :: m.receiptsNetOfGovernmentBenefits} =
      expenseMove m := by simp [expenseMove,byItem,meal]

def recaptureMoving (m : MoveRecord) :=
  if m.firstSubsequentYearTimeFailsAtClose then m.previouslyDeductedByElection else 0

def officeRelocation (shorterRoute : Nat) : MoveRecord :=
  let job := MovePurpose.mk true .employee .stateOrDC .stateOrDC .stateOrDC .stateOrDC
    false false false none false false false true
  let items := [MoveReceipt.mk .freight true false false true 4200,
    ⟨.travelOrLodging,false,true,true,true,800⟩, ⟨.meal,true,false,false,true,200⟩]
  ⟨job,true,some [4,3],[60,shorterRoute],.employee 39,none,false,items,1000,1000,0,0,0,0,false⟩

theorem shortest_route_controls :
    let m := expenseMove (officeRelocation 52)
    let n := expenseMove (officeRelocation 53)
    Relocate.allowed true m = false ∧ Relocate.allowed true n ∧
    Relocate.allowed false n = false ∧ (Relocate.result true n).deducted = 4000 ∧
    (Relocate.result true n).excluded = 1000 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
