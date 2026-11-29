import TaxLaw.LossResident
import TaxLaw.StateChoice

namespace TaxLaw.Alt
open Lean SourceReading
open TaxCode.Individual (Filing)

inductive Source where
  | direct | joint | partnership | sCorporation | regulatedFund | realEstateTrust | mortgageConduit
  deriving DecidableEq, Repr, ToJson, FromJson

inductive Measure where
  | outright | yearEndProfit | yearEndLoss | capitalOnSale | fixedDirectShare
  deriving DecidableEq, Repr, ToJson

/-- §17062(b)(4). A separate row for each interest on the
    return, including either spouse. Money in cents. -/
structure IncomeShare where
  through : Source
  closedOrDisposed : Bool
  entityReportsProfit : Bool
  businessReceipts : Nat
  nonbusinessReceipts : Nat
  returnsAndAllowances : Nat
  profitBps : Nat
  lossBps : Nat
  capitalBps : Nat
  directBps : Nat
  deriving Repr, ToJson, FromJson

def choose (x : IncomeShare) := match x.through with
  | .direct => Measure.outright
  | .joint => .fixedDirectShare
  | _ => if x.closedOrDisposed then .capitalOnSale else
         if x.entityReportsProfit then .yearEndProfit else .yearEndLoss

def proportion (x : IncomeShare) : Nat := match choose x with
  | .outright => 10000
  | .fixedDirectShare => x.directBps
  | .yearEndProfit => x.profitBps
  | .yearEndLoss => x.lossBps
  | .capitalOnSale => x.capitalBps

def receipts (x : IncomeShare) := x.businessReceipts+x.nonbusinessReceipts-x.returnsAndAllowances

structure AllTrades where
  shares : List IncomeShare
  allOwnerInterestsAndWeightsConfirmed : Bool
  taxableOwnerIncome : Int
  stateBusinessAdjustment : Int
  deriving Repr, ToJson, FromJson

def valid (b : AllTrades) := b.allOwnerInterestsAndWeightsConfirmed &&
  !b.shares.isEmpty && b.shares.all (fun x => proportion x ≤ 10000 &&
    x.returnsAndAllowances ≤ x.businessReceipts+x.nonbusinessReceipts)

def weighted (b : AllTrades) := (b.shares.map (fun q => receipts q * proportion q)).sum

/-- Aggregate exactly, then truncate for the INTEGER threshold
    only. The reported microdollar amount retains every digit. -/
def calcBusiness (b : AllTrades) : California.BusinessAMT :=
  ⟨weighted b / 1000000,b.taxableOwnerIncome,b.stateBusinessAdjustment⟩

def qualifies (b : AllTrades) := weighted b < 1000000000000 |> decide

theorem aggregate_threshold (b : AllTrades) :
    (calcBusiness b).grossReceipts < 1000000 ↔ qualifies b = true := by
  simp only [calcBusiness,qualifies,decide_eq_true_eq]; omega

def change (b : AllTrades) := California.businessAMT (calcBusiness b)

theorem receipt_effect (b : AllTrades) :
    change b = if qualifies b then -(b.taxableOwnerIncome.toNat:Int) else b.stateBusinessAdjustment := by
  unfold change California.businessAMT
  have h := aggregate_threshold b
  simp only [calcBusiness,California.pos] at *
  by_cases yes : qualifies b = true <;> simp [h,yes] <;> omega

def personalTax : Article "CA:17062" :=
  ⟨checked valid qualifies AllTrades.stateBusinessAdjustment
    (fun b => -(b.taxableOwnerIncome.toNat:Int)) change (fun b _ => receipt_effect b)⟩

def taxRateCA (y : Nat) : Option Nat :=
  if y < 1991 then none else some (if y < 1996 then 850 else if 2009 ≤ y && y < 2011 then 725 else 700)

def anyRegular (gross excludedRetroactiveLump : Nat) := gross-excludedRetroactiveLump

/-- The 2025 joint demonstration operates on wages and one
    ordinary, nonpassive, non-SE pass-through trade. Federal
    QBI is computed by the regular worksheet. -/
structure PersonalCase where
  joint : Bool
  wage : Nat
  ordinaryFederalQBI : Nat
  federalBusinessAdjustment : Int
  state : AllTrades
  standardResidentNoOtherItemsConfirmed : Bool
  deriving Repr, ToJson, FromJson

structure PersonalMinimum where
  method : List Measure
  fractionBps : List Nat
  grossInMillionths : Nat
  californiaExcludesBusiness : Bool
  businessChange : Int
  owner : Personal.Output
  deriving Repr, ToJson

def businessReturn (x : PersonalCase) : Except String PersonalMinimum := do
  let ca := x.state
  if !x.standardResidentNoOtherItemsConfirmed || !valid ca || x.wage < 40000 ||
     x.wage+x.ordinaryFederalQBI > 197300 || ca.taxableOwnerIncome < 0 then
    throw "Review qualified earnings, exclusions and the share and status of each business"
  let u := QBI.asColumn (QBI.ordinary 1 x.ordinaryFederalQBI 0)
  let home := {Loss.zero with
      wagesOneEarner := x.wage, joint := x.joint, spouseAge := if x.joint then some 38 else none,
      qbi? := some {QBI.empty with columns := [u]}}
  let p := Loss.simpleReturn home x.ordinaryFederalQBI ca.taxableOwnerIncome
    (x.ordinaryFederalQBI+x.federalBusinessAdjustment) ca.taxableOwnerIncome
  let r ← Personal.calculate {p with base := {p.base with california :=
    {p.base.california with preferences := {business := some (calcBusiness ca)}}}}
  return ⟨ca.shares.map choose,ca.shares.map proportion,weighted ca,qualifies ca,change ca,r⟩

def exampleShare (returnsCents : Nat) : IncomeShare :=
  ⟨.partnership,false,true,199990000,10000,returnsCents,5000,4800,6000,0⟩

def personalSample (refund : Nat) : PersonalCase :=
  ⟨true,130000,30000,140000,⟨[exampleShare refund],true,30000,140000⟩,true⟩

theorem no_intermediate_round :
    change (personalSample 1).state = -30000 ∧ change (personalSample 0).state = 140000 ∧
    (weighted (personalSample 1).state+5000) = weighted (personalSample 0).state := by decide +kernel

theorem sale_priority (x : IncomeShare) (s : x.through = .partnership)
    (sold : x.closedOrDisposed = true) : proportion x = x.capitalBps := by simp [proportion,choose,s,sold]

end TaxLaw.Alt
