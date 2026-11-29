import TaxLaw.AlternativeCreditBases
namespace TaxLaw.MinimumLaw
open Lean
inductive PublicationCost where
  | ordinary | land | depreciableProperty | acquiringAnotherPublishersBusiness
  deriving Repr, DecidableEq, ToJson, FromJson

structure Circulation where
  purposeToEstablishMaintainOrIncreasePeriodicalCirculation : Bool
  costType : PublicationCost
  outlay : Nat
  capitalizablePortionUnderApplicableRegulations : Nat
  outstandingElection : Bool
  electAllThisYear : Bool
  requestedRevocation : Bool
  permissionAndConditionsMetFromThisJurisdiction : Bool
  deriving Repr, ToJson, FromJson

def covers (x : Circulation) :=
  x.purposeToEstablishMaintainOrIncreasePeriodicalCirculation && x.costType == .ordinary
def bindingChoice (x : Circulation) :=
  x.electAllThisYear ||
    (x.outstandingElection && !(x.requestedRevocation && x.permissionAndConditionsMetFromThisJurisdiction))
def consistentElection (x : Circulation) :=
  x.capitalizablePortionUnderApplicableRegulations ≤ x.outlay &&
    !(x.electAllThisYear && x.requestedRevocation)

inductive CirculationRule where
  | separateProperty
  | treatment (binding : Bool) (capital expenseBefore59e : Nat)
  deriving DecidableEq, Repr, ToJson

def periodical (x : Circulation) : Option CirculationRule :=
  if !covers x then some .separateProperty
  else if !consistentElection x then none
  else
    let c := if bindingChoice x then x.capitalizablePortionUnderApplicableRegulations else 0
    some (.treatment (bindingChoice x) c (x.outlay-c))

def PriceTreatment (x : Circulation) : CirculationRule → Prop
  | .separateProperty => ¬x.purposeToEstablishMaintainOrIncreasePeriodicalCirculation ∨ x.costType ≠ .ordinary
  | .treatment renew c d =>
    covers x ∧ consistentElection x ∧
    (renew ↔ x.electAllThisYear ∨
        (x.outstandingElection ∧ (¬x.requestedRevocation ∨ ¬x.permissionAndConditionsMetFromThisJurisdiction))) ∧
    c+d=x.outlay ∧ c=(if renew then x.capitalizablePortionUnderApplicableRegulations else 0)

theorem election_for_entire_portion (x : Circulation) (v : CirculationRule) :
    periodical x = some v ↔ PriceTreatment x v := by
  have bound : consistentElection x → x.capitalizablePortionUnderApplicableRegulations ≤ x.outlay := by
    simp [consistentElection]; grind
  cases v <;> simp [periodical,PriceTreatment,covers,bindingChoice] <;> grind

def printedCirculation (permitted : Bool) : Circulation :=
  ⟨true,.ordinary,80000,50000,true,false,true,permitted⟩

open Alt (Allocation Expense Spend)
deriving instance Repr, ToJson, FromJson for Expense
deriving instance Repr, ToJson, FromJson for Spend
deriving instance Repr, ToJson for Allocation

/-- This path is for an individual who has established eligibility,
    made a valid partial election, and has no intervening disposal. -/
def electDeduction (x : Spend) : Option Allocation :=
  if Alt.costMayRun x then some (Alt.costYear x) else none

theorem no_overlap_on_election (x : Spend) (v : Allocation) :
    electDeduction x = some v ↔ Alt.costMayRun x ∧
      v = Alt.costYear x ∧
      (x.electedByOwner = x.otherwiseDeductible → v.separateMinimumNow = 0 ∧ v.checkIDCPreference = 0) := by
  have h := Alt.no_double_amortization x
  unfold electDeduction
  grind

def newCosts (kind : Expense) (share : Nat) : Spend :=
  ⟨kind,⟨2025,12,20⟩,60000,share,false,2025⟩
end TaxLaw.MinimumLaw
