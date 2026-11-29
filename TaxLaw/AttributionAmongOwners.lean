import TaxLaw.ProportionalTrustYears
namespace TaxLaw.FiduciaryLaw
open Lean
open TrustIncome (Powers OwnerSplit)

/-- §671. One item, or a divided part of an item, for which any
    subpart E ownership determination has already been made. -/
inductive Route where
  | grantor | otherOwner | subpartsABCD | notIndividualItem
  deriving Repr, DecidableEq, ToJson

inductive AccountItem where
  | receipt | deduction | credit
  deriving Repr, DecidableEq, ToJson, FromJson

structure AttributedItem where
  kind : AccountItem
  amount : Int
  ownerUnderSubpartEGrantorElseOther : Option Bool
  takenIntoAccountForIndividual : Bool
  dominionAndControl : Bool
  deriving Repr, ToJson, FromJson

def itemGoes (x : AttributedItem) : Route :=
  match x.ownerUnderSubpartEGrantorElseOther with
  | none => .subpartsABCD
  | some grantor =>
    if !x.takenIntoAccountForIndividual then .notIndividualItem
    else if grantor then .grantor else .otherOwner

def routeItem (x : AttributedItem) := (x.kind, x.amount, itemGoes x)

def RightToInclude (x : AttributedItem) : Route → Prop
  | .grantor => x.ownerUnderSubpartEGrantorElseOther=some true ∧ x.takenIntoAccountForIndividual
  | .otherOwner => x.ownerUnderSubpartEGrantorElseOther=some false ∧ x.takenIntoAccountForIndividual
  | .subpartsABCD => x.ownerUnderSubpartEGrantorElseOther=none
  | .notIndividualItem => x.ownerUnderSubpartEGrantorElseOther≠none ∧ ¬x.takenIntoAccountForIndividual

theorem keep_character_with_portion (x : AttributedItem) (v : AccountItem × Int × Route) :
    some (routeItem x)=some v ↔ v.1=x.kind ∧ v.2.1=x.amount ∧ RightToInclude x v.2.2 := by
  obtain ⟨k,n,r⟩ := v
  cases h : x.ownerUnderSubpartEGrantorElseOther <;>
    cases r <;> simp [routeItem,itemGoes,RightToInclude,h] <;> grind

theorem no_ownership_by_dominion_alone (x : AttributedItem) :
    routeItem {x with dominionAndControl:=true} = routeItem x := rfl

def WholeInterest (q : Powers) :=
  q.foreignTransferor679 ∨ TrustIncome.reversion q.revertsToGrantor ∨
  TrustIncome.enjoyment q.dispose ∨ TrustIncome.managerial q.admin ∨
  TrustIncome.revest q ∨ TrustIncome.benefit q

def grantorSplit (x : Powers) := (TrustIncome.assignPowers x).toOption

def Incidence (x : Powers) (v : OwnerSplit) :=
  TrustIncome.covered x ∧ v.byReversion=TrustIncome.reversion x.revertsToGrantor ∧
  v.byDisposal=TrustIncome.enjoyment x.dispose ∧ v.byManagement=TrustIncome.managerial x.admin ∧
  v.byRevocation=TrustIncome.revest x ∧ v.byBenefits=TrustIncome.benefit x ∧
  (WholeInterest x → v.grantorOrTransferor=x.interest) ∧
  (¬WholeInterest x → v.grantorOrTransferor=x.currentSupportOfAnotherActuallyPaid) ∧
  (x.otherCanVestAloneOrRetainsAfterRelease ∧ ¬x.otherDisclaimedPromptlyOrOnlyUnexercisedSupport →
      v.separateTrust=0) ∧
  (¬x.otherCanVestAloneOrRetainsAfterRelease ∨ x.otherDisclaimedPromptlyOrOnlyUnexercisedSupport →
      v.otherIncomePower=0) ∧
  v.grantorOrTransferor+v.otherIncomePower+v.separateTrust=x.interest

theorem grantor_takes_precedence (x : Powers) (v : OwnerSplit) :
    grantorSplit x=some v ↔ Incidence x v := by
  by_cases ok : TrustIncome.covered x
  · have cap : x.currentSupportOfAnotherActuallyPaid ≤ x.interest := by
      unfold TrustIncome.covered at ok
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      grind
    cases v
    simp [Incidence,grantorSplit,TrustIncome.assignPowers,ok,TrustIncome.incidence,
      TrustIncome.personalInterest,WholeInterest,Except.toOption,Except.pure,pure,Nat.min_eq_left cap]
    grind
  · simp [Incidence,grantorSplit,TrustIncome.assignPowers,ok]
    intro h;cases h
end TaxLaw.FiduciaryLaw
