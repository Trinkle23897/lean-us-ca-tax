import TaxLaw.CheckCorporateRailOwnership
import TaxLaw.CheckCorporateCaliforniaCharge

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

namespace Railroad
open California (Date)

inductive Membership where
  | parent
  | subsidiaryAtSomeTimeInPeriod
  | formerSubsidiaryByBonaFideStockSaleForFairValue (ceased : Date)
  | other
  deriving Repr, ToJson, FromJson, DecidableEq

def sold : Membership → Option Date
  | .formerSubsidiaryByBonaFideStockSaleForFairValue d => some d
  | _ => none

structure Claim where
  group : Chains
  groupRateClass : Industry
  chapter2MinimumAsUnitDollars : Nat
  lawfulCreditsAgainstThatTaxMillionths : Nat
  liableParty : Membership
  assessmentDate : Date
  wholeDeficiencyMillionths : Nat
  shareBasedOnProperlyAssignedNetIncomeMillionths : Nat
  ftbFindsUncollectibleFromParentAndRemainingFirms : Bool
  deriving Repr, ToJson, FromJson

def unitBeforeCredits (x : Claim) :=
  max (x.chapter2MinimumAsUnitDollars*1000000) ((taxableIncome x.group).toNat * bp x.groupRateClass)

def records (x : Claim) :=
  evidence x.group && x.assessmentDate.valid && (sold x.liableParty).all Date.valid &&
    x.shareBasedOnProperlyAssignedNetIncomeMillionths ≤ x.wholeDeficiencyMillionths &&
    x.lawfulCreditsAgainstThatTaxMillionths ≤ unitBeforeCredits x

def applies (x : Claim) := consolidates x.group && x.liableParty != .other

def soldBeforeAssessment (x : Claim) :=
  (sold x.liableParty).any (fun d => d.stamp < x.assessmentDate.stamp)

structure Liability where
  groupNetCents : Int
  severalLiabilityTaxMillionths : Nat
  severalDeficiencyMillionths : Nat
  mustWaitToDemandOrSueForDeficiency : Bool
  deriving Repr, ToJson, DecidableEq

def separateDebt (x : Claim) : Liability :=
  let (tax,extra,may) := CompanyLife.several ⟨unitBeforeCredits x-x.lawfulCreditsAgainstThatTaxMillionths,
    x.wholeDeficiencyMillionths,x.shareBasedOnProperlyAssignedNetIncomeMillionths,
    (sold x.liableParty).isSome,soldBeforeAssessment x,x.ftbFindsUncollectibleFromParentAndRemainingFirms⟩
  ⟨CompanyLife.consolidated (arrangement x.group),tax,extra,!may⟩

def Debt (x : Claim) (v : Liability) :=
  let prior := ∃ d, sold x.liableParty = some d ∧ d.stamp < x.assessmentDate.stamp
  v.groupNetCents = taxableIncome x.group ∧
   (∃ rate, Rate2025 x.groupRateClass rate ∧
     v.severalLiabilityTaxMillionths + x.lawfulCreditsAgainstThatTaxMillionths =
       max (v.groupNetCents.toNat * rate) (1000000*x.chapter2MinimumAsUnitDollars)) ∧
   ((prior ∧ v.severalDeficiencyMillionths = x.shareBasedOnProperlyAssignedNetIncomeMillionths) ∨
    (¬prior ∧ v.severalDeficiencyMillionths = x.wholeDeficiencyMillionths)) ∧
   (v.mustWaitToDemandOrSueForDeficiency ↔
      ¬x.ftbFindsUncollectibleFromParentAndRemainingFirms ∧ sold x.liableParty ≠ none)

theorem each_member_severally (x : Claim) (ok : records x) (v : Liability) :
    separateDebt x = v ↔ Debt x v := by
  have a := ok
  simp only [records, Bool.and_eq_true, decide_eq_true_eq] at a
  have enough : x.lawfulCreditsAgainstThatTaxMillionths ≤ unitBeforeCredits x := a.2
  have limit : x.shareBasedOnProperlyAssignedNetIncomeMillionths ≤ x.wholeDeficiencyMillionths := a.1.2
  cases v
  cases s:sold x.liableParty <;>
    simp [separateDebt,CompanyLife.several,Debt,soldBeforeAssessment,s,limit,
      parent_and_subsidiaries,←rate_schedule,unitBeforeCredits,Nat.mul_comm,Nat.max_comm] at * <;> grind

def amountGap := "核实控股日、成员出售和评定日期、合并税款、抵免与可分配的少缴税款"

def memberClaim (x : Claim) :=
  requireFacts (records x) amountGap (assess (applies x) (sold x.liableParty).isSome (separateDebt x))

def Several (x : Claim) (y : Outcome Liability) :=
  Supported (records x) amountGap
    (Determination (Affiliation x.group ∧ x.group.consolidatedReturnFiled ∧ x.liableParty ≠ .other)
       (sold x.liableParty ≠ none) (Debt x) y) y

theorem parent_first (x : Claim) (y : Outcome Liability) :
    memberClaim x = y ↔ Several x y := by
  by_cases ok:records x
  · exact supported Iff.rfl (determines (by simp [applies,consolidates,both_records,and_assoc])
       (by cases sold x.liableParty <;> simp) (each_member_severally x ok) y)
  · simp [memberClaim,Several,ok,requireFacts,Supported]
    exact eq_comm

def saleOfStock : Claim :=
  ⟨testGroup 80, nonfinancial, 800, 0, .formerSubsidiaryByBonaFideStockSaleForFairValue ⟨2026,3,1⟩,
   ⟨2026,7,1⟩, 100000000, 20000000, false⟩
def payment := rule Several memberClaim parent_first saleOfStock

theorem variation_in_sale_date :
    memberClaim saleOfStock = .special ⟨1000000,884000000,20000000,true⟩ ∧
    memberClaim {saleOfStock with assessmentDate := ⟨2026,3,1⟩} =
      .special ⟨1000000,884000000,100000000,true⟩ ∧
    memberClaim {saleOfStock with ftbFindsUncollectibleFromParentAndRemainingFirms := true} =
      .special ⟨1000000,884000000,20000000,false⟩ := by decide +kernel

end Railroad
end TaxLaw.CheckCorporate
