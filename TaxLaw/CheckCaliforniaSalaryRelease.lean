import TaxLaw.CheckCaliforniaLevyExemptions

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

structure FTBLevy where
  accountPart : String
  levied : Bool
  seized : Bool
  jeopardyAssessmentArticleAt19081 : Bool
  exemptionNoticeInWriting : Bool
  costOfSaleToState : Nat
  debtForLevy : Nat
  advocateOrderedReleaseOnHealthOrWelfareFindingForTaxpayerOrFamily : Bool
  proceedsInadequateForReasonableReduction : Bool
  proceduralViolationInIssuance : Bool
  installmentAgreementUnder : Option String
  agreementDebtID : Nat
  levyDebtID : Nat
  agreementsAllowingLevy : List String
  helpsCollection : Bool
  bestForTaxpayerAndState : Bool
  otherReleaseGroundsFoundAppropriateByFTB : List String
  salaryOrWageLevyUnderChapterAt706010 : Bool
  agreedWithTaxpayerTaxUncollectible : Bool
  dischargedFromCollectibilityUnder16301point6 : Bool
  debtSatisfied : Bool
  deriving Repr, ToJson, FromJson

structure LevyConsequences where
  mustRelease : Bool
  wageReleaseAsSoonAsPracticable : Bool
  saleProhibitedUntilWrittenExemptionNotice : Bool
  deriving Repr, DecidableEq, ToJson

def groundsForLevyRelease (x : FTBLevy) : Bool :=
  let installment := x.installmentAgreementUnder == some "19008" &&
    x.agreementDebtID == x.levyDebtID && x.agreementsAllowingLevy.isEmpty
  x.costOfSaleToState > x.debtForLevy || x.advocateOrderedReleaseOnHealthOrWelfareFindingForTaxpayerOrFamily ||
    x.proceedsInadequateForReasonableReduction || x.proceduralViolationInIssuance || installment ||
    x.helpsCollection || x.bestForTaxpayerAndState || !x.otherReleaseGroundsFoundAppropriateByFTB.isEmpty

def appropriateRelease (x : FTBLevy) : Prop :=
  x.debtForLevy < x.costOfSaleToState ∨ x.proceedsInadequateForReasonableReduction ∨
    x.advocateOrderedReleaseOnHealthOrWelfareFindingForTaxpayerOrFamily ∨ x.proceduralViolationInIssuance ∨
    (x.levyDebtID = x.agreementDebtID ∧ x.agreementsAllowingLevy = [] ∧ x.installmentAgreementUnder = some "19008") ∨
    x.bestForTaxpayerAndState ∨ x.helpsCollection ∨ x.otherReleaseGroundsFoundAppropriateByFTB ≠ []

theorem releaseGrounds_agree (x : FTBLevy) : groundsForLevyRelease x = true ↔ appropriateRelease x := by
  simp [groundsForLevyRelease,appropriateRelease]; grind

def releaseRun (x : FTBLevy) : Outcome LevyConsequences :=
  let salary := x.levied && x.salaryOrWageLevyUnderChapterAt706010 && x.agreedWithTaxpayerTaxUncollectible &&
    (!x.dischargedFromCollectibilityUnder16301point6 || x.debtSatisfied)
  ordinaryWhen (x.accountPart == "10.2" && (x.levied || x.seized) && !x.jeopardyAssessmentArticleAt19081)
    ⟨salary || (x.levied && groundsForLevyRelease x),salary,x.seized && !x.exemptionNoticeInWriting⟩

def releaseLaw (x : FTBLevy) : Outcome LevyConsequences → Prop :=
  effectLaw (¬x.jeopardyAssessmentArticleAt19081 ∧ (x.seized ∨ x.levied) ∧ x.accountPart = "10.2") fun r =>
    (r.wageReleaseAsSoonAsPracticable ↔ x.agreedWithTaxpayerTaxUncollectible ∧ x.levied ∧
      x.salaryOrWageLevyUnderChapterAt706010 ∧ (x.dischargedFromCollectibilityUnder16301point6 → x.debtSatisfied)) ∧
    (r.mustRelease ↔ (appropriateRelease x ∧ x.levied) ∨ r.wageReleaseAsSoonAsPracticable) ∧
    (r.saleProhibitedUntilWrittenExemptionNotice ↔ ¬x.exemptionNoticeInWriting ∧ x.seized)

theorem release_agrees (x : FTBLevy) (y : Outcome LevyConsequences) :
    releaseRun x = y ↔ releaseLaw x y := by
  apply effect_agrees
  · simp; grind
  · rintro ⟨a,b,c⟩
    rw [LevyConsequences.mk.injEq,bool_equivalence _ a,bool_equivalence _ b,bool_equivalence _ c]
    simp [releaseGrounds_agree]; grind

def uncollectibleWages : FTBLevy :=
  ⟨"10.2",true,false,false,false,0,90000,false,false,false,none,0,1,[],false,false,[],true,true,true,false⟩

def releaseWages : Rule := rule releaseLaw releaseRun release_agrees uncollectibleWages

theorem salary_discharge_and_satisfaction :
    releaseRun uncollectibleWages = .ordinary ⟨false,false,false⟩ ∧
    releaseRun {uncollectibleWages with debtSatisfied := true} = .ordinary ⟨true,true,false⟩ ∧
    releaseRun {uncollectibleWages with proceduralViolationInIssuance := true} =
      .ordinary ⟨true,false,false⟩ := by decide +kernel

end TaxLaw.CheckCalifornia
