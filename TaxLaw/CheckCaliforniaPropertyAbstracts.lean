import TaxLaw.CheckCaliforniaPropertyRoll

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

/-- Distinct from the election about splitting personal property tax. -/
structure AbstractResolution where
  county : Nat
  adoptionDaysAfterAugustFirstPrecedingLien : Int
  effectiveDateSpecified : Bool
  daysSinceEffectiveDate : Int
  requestedByAssessor : Bool
  requestedByAuditor : Bool
  requestedByCollector : Bool
  completeUnpaidAbstractPreparedAndAuditorCertifiedBeforeAdoption : Bool
  collectorUsingAndContinuingUse : Bool
  deriving Repr, ToJson, FromJson

structure CountyBooks where
  roll : Roll
  supervisorsAbstractResolution : Option AbstractResolution
  afterSecondInstallmentDelinquency : Bool
  daysSinceDeclarationOfDefault : Option Int
  deriving Repr, ToJson, FromJson

def abstractChosen (x : CountyBooks) : Bool :=
  x.supervisorsAbstractResolution.any fun r =>
    r.county == x.roll.county && r.completeUnpaidAbstractPreparedAndAuditorCertifiedBeforeAdoption &&
    r.collectorUsingAndContinuingUse && r.daysSinceEffectiveDate ≥ 0 &&
      (r.adoptionDaysAfterAugustFirstPrecedingLien ≤ 0 ||
       (r.effectiveDateSpecified && r.requestedByAssessor && r.requestedByAuditor && r.requestedByCollector))

def abstractAuthorized (x : CountyBooks) : Prop :=
  ∃ r, x.supervisorsAbstractResolution = some r ∧ x.roll.county = r.county ∧
     (r.adoptionDaysAfterAugustFirstPrecedingLien > 0 →
        r.requestedByCollector ∧ r.requestedByAuditor ∧ r.requestedByAssessor ∧ r.effectiveDateSpecified) ∧
     0 ≤ r.daysSinceEffectiveDate ∧ r.collectorUsingAndContinuingUse ∧
     r.completeUnpaidAbstractPreparedAndAuditorCertifiedBeforeAdoption

theorem abstractChosen_agrees (x : CountyBooks) :
    abstractChosen x = true ↔ abstractAuthorized x := by
  cases h : x.supervisorsAbstractResolution <;> simp [abstractChosen,abstractAuthorized,h]; grind

inductive BookCode where
  | securedRoll | delinquentRoll | abstractList | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive AbstractDuty where
  | prepareDelinquentRollAllSecuredDetailsSortedNumericallyOrAlphabetically
  | annuallyInsertOrPrepareUnpaidSecuredItemsUnderPart7Chapter4
  | replaceDelinquentEntry (book : BookCode)
  deriving Repr, DecidableEq, ToJson

inductive BookRule where
  | delinquent (splitPersonal : Bool)
  | adoption
  | substitution
  deriving Repr, DecidableEq

def abstractRun (k : BookRule) (x : CountyBooks) : Outcome AbstractDuty :=
  match k with
  | .delinquent split => ordinaryWhen
      (!abstractChosen x && x.afterSecondInstallmentDelinquency && alternative x.roll == split)
      .prepareDelinquentRollAllSecuredDetailsSortedNumericallyOrAlphabetically
  | .adoption => ordinaryWhen (abstractChosen x) .annuallyInsertOrPrepareUnpaidSecuredItemsUnderPart7Chapter4
  | .substitution => resolveCases (abstractChosen x) (x.daysSinceDeclarationOfDefault.any (· > 0))
      (.replaceDelinquentEntry .securedRoll) (.replaceDelinquentEntry .abstractList)

def abstractLaw (k : BookRule) (x : CountyBooks) : Outcome AbstractDuty → Prop :=
  match k with
  | .delinquent split => effectLaw
      (x.afterSecondInstallmentDelinquency ∧ (split ↔ supervisorsOrdered x.roll) ∧ ¬abstractAuthorized x)
      (· = .prepareDelinquentRollAllSecuredDetailsSortedNumericallyOrAlphabetically)
  | .adoption => effectLaw (abstractAuthorized x) (· = .annuallyInsertOrPrepareUnpaidSecuredItemsUnderPart7Chapter4)
  | .substitution => legalCases (abstractAuthorized x)
      (∃ d, x.daysSinceDeclarationOfDefault = some d ∧ d ≥ 1)
      (.replaceDelinquentEntry .securedRoll) (.replaceDelinquentEntry .abstractList)

theorem abstract_agrees (k : BookRule) (x : CountyBooks) (y : Outcome AbstractDuty) :
    abstractRun k x = y ↔ abstractLaw k x y := by
  cases k with
  | delinquent split =>
    apply effect_agrees
    · simp [← abstractChosen_agrees,← alternative_agrees]; grind
    · intro a; exact eq_comm
  | adoption => exact effect_agrees (abstractChosen_agrees x) (fun _ => eq_comm) y
  | substitution =>
    apply cases_agree (abstractChosen_agrees x)
    simp [Option.any_eq_true]; grind

def abstractExample (used split : Bool) : CountyBooks :=
  let r : AbstractResolution := ⟨1,10,true,365,true,true,true,true,true⟩
  ⟨sampleCounty split,if used then some r else none,true,some 1⟩

def prepareBooks (k : BookRule) : Rule :=
  let x := match k with
    | .delinquent split => abstractExample false split
    | _ => abstractExample true false
  rule (abstractLaw k) (abstractRun k) (abstract_agrees k) x

structure CollectorMisconduct where
  books : CountyBooks
  daysRefusedOrNeglectedDivision1PaymentOrSettlement : Nat
  taxesChargedCents : Nat
  districtAttorneyNeglectedDuty : Bool
  suitCommenced : Bool
  deriving Repr, ToJson, FromJson

structure CollectionSuit where
  collectorLiableCents : Nat
  districtAttorneyMustSueCollectorAndSureties : Bool
  controllerOrSupervisorsMayRequireSuit : Bool
  creditForOutstandingTaxesForbidden : Bool
  deriving Repr, DecidableEq, ToJson

def collectorRun (useAbstract : Bool) (x : CollectorMisconduct) : Outcome CollectionSuit :=
  ordinaryWhen (abstractChosen x.books == useAbstract && 5 ≤ x.daysRefusedOrNeglectedDivision1PaymentOrSettlement)
    ⟨x.taxesChargedCents,true,x.districtAttorneyNeglectedDuty,x.suitCommenced⟩

def collectorLaw (useAbstract : Bool) (x : CollectorMisconduct) : Outcome CollectionSuit → Prop :=
  effectLaw (x.daysRefusedOrNeglectedDivision1PaymentOrSettlement > 4 ∧
    (useAbstract ↔ abstractAuthorized x.books)) fun c =>
      c.collectorLiableCents = x.taxesChargedCents ∧ c.districtAttorneyMustSueCollectorAndSureties ∧
      (c.controllerOrSupervisorsMayRequireSuit ↔ x.districtAttorneyNeglectedDuty) ∧
      (c.creditForOutstandingTaxesForbidden ↔ x.suitCommenced)

theorem collector_agrees (a : Bool) (x : CollectorMisconduct) (y : Outcome CollectionSuit) :
    collectorRun a x = y ↔ collectorLaw a x y := by
  apply effect_agrees
  · simp [← abstractChosen_agrees]; grind
  · rintro ⟨n,s,b,c⟩
    rw [CollectionSuit.mk.injEq,bool_equivalence _ b,bool_equivalence _ c]
    simp; grind

def collector (alt : Bool) : Rule :=
  rule (collectorLaw alt) (collectorRun alt) (collector_agrees alt)
    ⟨abstractExample alt false,5,400000,true,false⟩

theorem subsequent_day_and_five_day_threshold :
    abstractRun .substitution {abstractExample true false with daysSinceDeclarationOfDefault := some 0} =
      .ordinary (.replaceDelinquentEntry .securedRoll) ∧
    abstractRun .substitution (abstractExample true false) = .special (.replaceDelinquentEntry .abstractList) ∧
    collectorRun false ⟨abstractExample false true,4,10000,false,true⟩ = .outside := by decide +kernel

end TaxLaw.CheckCalifornia
