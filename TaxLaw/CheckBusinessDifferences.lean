import TaxLaw.StatutoryCheck
import TaxLaw.MethodChanges
import TaxLaw.BasisChanges
import TaxLaw.MACRS

namespace TaxLaw.CheckBusinessDifferences
open Lean StatutoryCheck
open California (Date)

inductive Excise where
  | buyback4501 | drug5000D | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure Payment where
  assessedUnder : Excise
  amountOfTax : Nat
  deriving Repr, ToJson, FromJson

def disallow (k : Excise) (p : Payment) : Outcome Nat :=
  if k == p.assessedUnder then .ordinary p.amountOfTax else .outside

def NotDeductible (k : Excise) (p : Payment) (y : Outcome Nat) :=
  (p.assessedUnder = k ∧ y = .ordinary p.amountOfTax) ∨
  (p.assessedUnder ≠ k ∧ y = .outside)

theorem charged_under (k : Excise) (p : Payment) (v : Outcome Nat) :
    disallow k p = v ↔ NotDeductible k p v := by
  simp [disallow, NotDeductible]
  grind

def federalCharge (k : Excise) := rule (NotDeductible k) (disallow k) (charged_under k) ⟨k,5700⟩

structure Card where
  creditOrDebitIssuerFee : Bool
  spreadAsDiscountOrYieldInAFS : Bool
  otherwiseCreatesOrIncreasesOID : Bool
  afsYear : Nat
  rightFixedYear : Nat
  ascertainableYear : Nat
  deriving Repr, ToJson, FromJson

def specified (x : Card) := x.creditOrDebitIssuerFee &&
  !x.spreadAsDiscountOrYieldInAFS && x.otherwiseCreatesOrIncreasesOID

def events (x : Card) : Alt.Accrual :=
  ⟨some x.rightFixedYear,some x.ascertainableYear,some x.afsYear,false,false,false⟩

def accrue (x : Card) : Outcome Nat :=
  if specified x then .special ((Accounts.reportYear true (events x)).getD 0) else .outside

def Receivable (x : Card) (y : Outcome Nat) :=
  let cardFee := x.creditOrDebitIssuerFee ∧ ¬x.spreadAsDiscountOrYieldInAFS ∧ x.otherwiseCreatesOrIncreasesOID
  (cardFee ∧ y = .special (max x.rightFixedYear x.ascertainableYear)) ∨
    (¬cardFee ∧ y = .outside)

theorem timing (x : Card) (y : Outcome Nat) : accrue x = y ↔ Receivable x y := by
  have usual := Accounts.no_acceleration (events x) rfl
  simp only [accrue, Receivable, usual]
  simp [Alt.allEvents,events,specified]
  grind

def cashAdvance : Card := ⟨true,false,true,2025,2026,2025⟩
def card := rule Receivable accrue timing cashAdvance

theorem different_accrual :
    Accounts.reportYear false (events cashAdvance) = some 2025 ∧
    accrue cashAdvance = .special 2026 := by decide +kernel

structure DispositionElection where
  stateSCompany : Bool
  transaction : Date
  validFederal338 : Bool
  stateAttempt : Option Bool
  deriving Repr, ToJson, FromJson

structure Election where
  treatPurchaseAsAssetAcquisition : Bool
  separateStateElectionAllowed : Bool
  follow1371d : Bool
  follow1371f : Bool
  deriving Repr, ToJson, DecidableEq

def honor (p : DispositionElection) : Outcome Election :=
  if !p.transaction.valid2025 then .needs "Verify the 2025 transaction date."
  else if p.stateSCompany then .ordinary ⟨p.validFederal338,false,false,false⟩ else .outside

def SShareholders (p : DispositionElection) (v : Outcome Election) :=
  (¬p.transaction.valid2025 ∧ v = .needs "Verify the 2025 transaction date.") ∨
  (p.transaction.valid2025 ∧ ((¬p.stateSCompany ∧ v = .outside) ∨
    (p.stateSCompany ∧ ∃ b, v = .ordinary ⟨b,false,false,false⟩ ∧ b = p.validFederal338)))

theorem federal_choice (p : DispositionElection) (v : Outcome Election) :
    honor p = v ↔ SShareholders p v := by
  unfold honor SShareholders
  cases p.transaction.valid2025 <;> cases p.stateSCompany <;> simp <;> exact eq_comm

def merger := rule SShareholders honor federal_choice ⟨true,⟨2025,1,28⟩,true,some false⟩

theorem no_override (p : DispositionElection) (x : Option Bool) :
    honor {p with stateAttempt := x} = honor p := rfl

structure Automobile where
  car : Machine.Car
  property243567 : Bool
  classLifeMonths : Nat
  periodFor243567 : Nat
  deriving Repr, ToJson, FromJson

structure Limit where
  permittedDollars : Nat
  recoveryMonths : Nat
  noPredominantBusinessUse : Bool
  investmentTaxCredit : Bool
  deriving Repr, ToJson, DecidableEq

private def badCar : Outcome Limit := .needs "Check first year and business use."

def car2025 (x : Automobile) : Outcome Limit :=
  let c := x.car
  if c.useBP > 10000 || c.yearSinceService != 1 then badCar else
    .ordinary ⟨Machine.limitedAuto true c,
      (if x.property243567 then x.periodFor243567 else x.classLifeMonths),c.useBP ≤ 5000,false⟩

def Cap (x : Automobile) (v : Outcome Limit) :=
  let c := x.car
  let valid := c.useBP ≤ 10000 ∧ c.yearSinceService = 1
  let limit := if c.truckOrVan then 4360 else 3860
  let period := if x.property243567 then x.periodFor243567 else x.classLifeMonths
  (¬valid ∧ v = badCar) ∨ (valid ∧ v =
      .ordinary ⟨min ((limit*c.useBP + 5000)/10000) c.otherwiseAllowed,period,decide (c.useBP ≤ 5000),false⟩)

theorem first_year (x : Automobile) (v : Outcome Limit) : car2025 x = v ↔ Cap x v := by
  by_cases h : x.car.yearSinceService = 1 <;> by_cases u : x.car.useBP ≤ 10000 <;>
    simp [car2025,Cap,Machine.limitedAuto,Machine.capAuto,h,u,Nat.min_comm x.car.otherwiseAllowed] <;> grind

def passenger := rule Cap car2025 first_year ⟨⟨false,true,1,7500,17000⟩,false,60,60⟩

inductive Adjustment where
  | exploration (benefit allowable : Nat)
  | deducted (number : String) (amount : Nat)
  | openSpace (governmentSection : Nat)
  | purchaseTax (claimed1705213 : Bool)
  | cleanFuel (placed : Date) (federalAdjustment : Int)
  | qualifiedOpportunityFund
  deriving Repr, ToJson, FromJson

def event : Adjustment → Disposition.CAChange
  | .exploration a b => .explorationFormer17689 a b
  | .deducted k n => .specialDeducted k n
  | .openSpace k => .fee k
  | .purchaseTax c => .salesAcquisition c
  | .cleanFuel d n => .cleanFuel d.stamp n
  | .qualifiedOpportunityFund => .opportunityZone38

def usable : Adjustment → Bool
  | .cleanFuel d _ => d.valid
  | _ => true

private def evidence : Outcome Int := .needs "Check the placed-in-service date."

def adjust (q : Adjustment) : Outcome Int :=
  if !usable q then evidence else
  match Disposition.supplement false (event q) with
  | .ordinary n => .ordinary n
  | _ => .outside

def AppliesWhen (p : Prop) (n : Int) (v : Outcome Int) :=
  (p ∧ v = .ordinary n) ∨ (¬p ∧ v = .outside)

def Basis (q : Adjustment) (v : Outcome Int) : Prop :=
  match q with
  | .exploration a b => v = .ordinary (min (-(a:Int)) (-(b:Int)))
  | .deducted k n => AppliesWhen (k = "17252.5" ∨ k = "17265" ∨ k = "17266") (-(n:Int)) v
  | .openSpace k => AppliesWhen (k = 51061 ∨ k = 51093 ∨ k = 51142) 0 v
  | .purchaseTax c => AppliesWhen c 0 v
  | .cleanFuel d n => (¬d.valid ∧ v = evidence) ∨ (d.valid ∧ AppliesWhen (19930630 < d.stamp) n v)
  | .qualifiedOpportunityFund => v = .ordinary 0

theorem basis_effect (q : Adjustment) (v : Outcome Int) : adjust q = v ↔ Basis q v := by
  cases q with
  | exploration a b =>
    have h : -(max (a:Int) (b:Int)) = min (-(a:Int)) (-(b:Int)) := by omega
    change Outcome.ordinary (-(max (a:Int) (b:Int))) = v ↔ v = .ordinary _
    rw [h]
    exact eq_comm
  | qualifiedOpportunityFund => exact eq_comm
  | _ =>
    simp [adjust,usable,event,Disposition.supplement,Disposition.openFees,Basis,AppliesWhen]
    grind

def basis := rule Basis adjust basis_effect (.exploration 700 950)

structure Liquidation where
  under332 : Bool
  insurerDistributes : Bool
  insurerOwns80Percent : Bool
  regulatingExceptionOrGrantedRelief : Bool
  distributed : Nat
  availableEarningsProfits : Nat
  deriving Repr, ToJson, FromJson

structure Distribution where
  exclude337aAnd337b1 : Bool
  deemedDividendSubjectTo24410 : Nat
  deriving Repr, ToJson, DecidableEq

def distribute (q : Liquidation) : Outcome Distribution :=
  if !q.under332 || !(q.insurerDistributes || q.insurerOwns80Percent) then .outside
  else if q.regulatingExceptionOrGrantedRelief then .needs "Apply the terms of the regulation or relief."
  else .ordinary ⟨q.insurerOwns80Percent,
      (if q.insurerDistributes then min q.distributed q.availableEarningsProfits else 0)⟩

def Transfers (q : Liquidation) (v : Outcome Distribution) :=
  let applicable := q.under332 ∧ (q.insurerDistributes ∨ q.insurerOwns80Percent)
  (¬applicable ∧ v = .outside) ∨
  (applicable ∧ ((q.regulatingExceptionOrGrantedRelief ∧ v = .needs "Apply the terms of the regulation or relief.") ∨
    (¬q.regulatingExceptionOrGrantedRelief ∧ ∃ n,
      n = (if q.insurerDistributes then q.distributed - (q.distributed - q.availableEarningsProfits) else 0) ∧
      v = .ordinary ⟨q.insurerOwns80Percent,n⟩)))

theorem both_roles (q : Liquidation) (v : Outcome Distribution) : distribute q = v ↔ Transfers q v := by
  have amount : q.distributed - (q.distributed - q.availableEarningsProfits) =
      min q.distributed q.availableEarningsProfits := by omega
  simp [distribute,Transfers,amount]
  grind

def insurance := rule Transfers distribute both_roles ⟨true,true,false,false,6000,4000⟩
end TaxLaw.CheckBusinessDifferences
