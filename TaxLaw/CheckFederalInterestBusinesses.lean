import TaxLaw.StatutoryCheck
import TaxLaw.BusinessInterest

namespace TaxLaw.CheckFederalInterestBusinesses
open Lean StatutoryCheck

open Interest (Entity Receipts Vehicle)

-- Each entry covers a separately allocated activity. Mixed regulated
-- and unregulated sales use allocations under §1.163(j)-10.
inductive Election where
  | neverMade | timelyAndContinuing | validWithdrawal202617
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Utility where
  | electricityWaterOrSewage | localGasOrSteam | gasOrSteamPipeline | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Rates where
  | federalStateLocalOrCommission (costAndReturn : Bool)
  | electricCooperative | notApproved
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Trade where
  | regular | employee | investment163d
  | realProperty469c7C (election : Election)
  | farm263Ae4OrCooperative199Ag4 (election : Election)
  | utility (item : Utility) (basis : Rates) (election : Election) (designatedBySecretary : Bool)
  deriving Repr, ToJson, FromJson

inductive Group where
  | subject | employee | investment
  | exceptReal168g1FADS | exceptFarm168g1GADS | exceptUtilityNoBonus
  deriving Repr, DecidableEq, ToJson

def group (corp : Bool) : Trade → Group
  | .employee => .employee
  | .investment163d => if corp then .subject else .investment
  | .realProperty469c7C .timelyAndContinuing => .exceptReal168g1FADS
  | .farm263Ae4OrCooperative199Ag4 .timelyAndContinuing => .exceptFarm168g1GADS
  | .utility u r e designated =>
    if designated || (u != .other && r != .notApproved && (e == .timelyAndContinuing ||
        r == .electricCooperative || r == .federalStateLocalOrCommission true))
    then .exceptUtilityNoBonus else .subject
  | _ => .subject

structure Inventory where
  vehicle : Vehicle
  financesInventoryHeldForSaleOrLease : Bool
  securedByAcquiredInventory : Bool
  interestCents : Nat
  deriving Repr, ToJson, FromJson

def floorFinancing (v : Inventory) :=
  Interest.floorCredit v.vehicle v.financesInventoryHeldForSaleOrLease v.securedByAcquiredInventory
    v.interestCents

structure Activity where
  kind : Trade
  beforeCapitalizationCents : Nat
  capitalizedCents : Nat
  interestIncomeCents : Nat
  inventoryFinancing : List Inventory
  deriving Repr, ToJson, FromJson

def current (a : Activity) := a.beforeCapitalizationCents - a.capitalizedCents
def floorInterest (a : Activity) := (a.inventoryFinancing.map floorFinancing).sum

structure Accounts where
  currentCents : Nat := 0
  interestIncomeCents : Nat := 0
  floorInterestCents : Nat := 0
  deductedOutsideJ : Nat := 0
  investmentClassified : Nat := 0
  employeeBarred : Nat := 0
  capitalizedCents : Nat := 0
  deriving Repr, DecidableEq, ToJson

def record (c : Bool) (b : Accounts) (a : Activity) :=
  let b := {b with capitalizedCents := b.capitalizedCents+a.capitalizedCents}
  match group c a.kind with
  | .employee => {b with employeeBarred := b.employeeBarred+current a}
  | .investment => {b with investmentClassified := b.investmentClassified+current a}
  | .subject =>
    {b with
      currentCents := b.currentCents+current a
      interestIncomeCents := b.interestIncomeCents+a.interestIncomeCents
      floorInterestCents := b.floorInterestCents+floorInterest a}
  | _ => {b with deductedOutsideJ := b.deductedOutsideJ+current a}

def amount (a : Accounts) :=
  a.currentCents+a.investmentClassified+a.employeeBarred+a.deductedOutsideJ+a.capitalizedCents

theorem capital_first_2025 (c : Bool) (a : Accounts) (b : Activity)
    (h : b.capitalizedCents ≤ b.beforeCapitalizationCents) :
    amount (record c a b) = amount a + b.beforeCapitalizationCents := by
  unfold record
  cases group c b.kind <;> simp [amount,current] <;> omega

structure ReceiptsTest where
  shelter448a3 : Bool
  -- Some [] means a first taxable year with no predecessor.
  precedingAggregatedYearsCents : Option (List Receipts)
  deriving Repr, ToJson, FromJson

def validHistory (h : List Receipts) :=
  h.length ≤ 3 && h.all fun r =>
    0 < r.months && r.months ≤ 12 && r.returnsAndAllowances ≤ r.gross

def meets448 (h : List Receipts) :=
  decide ((h.map Interest.annual).sum ≤ 3100000000*27720*h.length)

def small (x : ReceiptsTest) :=
  if x.shelter448a3 then some false else
    x.precedingAggregatedYearsCents.bind (fun h => if validHistory h then some (meets448 h) else none)

def grossLimit (x : ReceiptsTest) (b : Bool) : Prop :=
  (x.shelter448a3 ∧ b = false) ∨
  (x.shelter448a3 = false ∧ ∃ h ∈ x.precedingAggregatedYearsCents,
    validHistory h ∧ (b = true ↔ (h.map Interest.annual).sum ≤ h.length*27720*3100000000))

theorem receipts_or_shelter (x : ReceiptsTest) (t : Bool) :
    small x = some t ↔ grossLimit x t := by
  cases h : x.shelter448a3 <;> cases e : x.precedingAggregatedYearsCents <;>
    simp [small,grossLimit,h,e,meets448] <;> grind

theorem short_year_boundary :
    small ⟨false,some [⟨3,775000000,0⟩]⟩ = some true ∧
    small ⟨false,some [⟨3,775000001,0⟩]⟩ = some false ∧
    small ⟨false,none⟩ = none ∧ small ⟨true,none⟩ = some false ∧
    group false (.utility .gasOrSteamPipeline (.federalStateLocalOrCommission false) .neverMade false) =
      .subject ∧
    group false (.utility .gasOrSteamPipeline (.federalStateLocalOrCommission true) .neverMade false) =
      .exceptUtilityNoBonus := by decide +kernel

end TaxLaw.CheckFederalInterestBusinesses
