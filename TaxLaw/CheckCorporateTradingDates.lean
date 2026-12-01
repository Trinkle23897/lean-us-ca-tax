import TaxLaw.CheckCorporateStatePresence
import TaxLaw.PartnershipAssessment

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

open California (Date)

namespace Traded

/-- PL 100–203 §10211(c)(2). newLine gives the first addition of
    a substantial new line of business after December 17, 1987. -/
structure ElectionHistory where
  publicOnDecember17 : Bool
  proposedPublicSECRegistration : Option Date
  stateCommissionApplicationToRestructureAsPublic : Option Date
  newLine : Option Date
  corporateUnderAWithOrWithoutC1 : List Nat
  consentAndElectionInFirstFederalYearAfter1997 : Bool
  federalRevocationEffective : Option Date
  deriving Repr, ToJson, FromJson

def ElectionHistory.complete (e : ElectionHistory) :=
  e.proposedPublicSECRegistration.all Date.valid && e.stateCommissionApplicationToRestructureAsPublic.all Date.valid &&
  e.newLine.all (fun d => d.valid && d.stamp > 19871217) &&
  e.federalRevocationEffective.all (fun d => d.valid && d.stamp > 19971231)

def registered (e : ElectionHistory) :=
  e.publicOnDecember17 || e.proposedPublicSECRegistration.any (·.stamp ≤ 19871217) ||
    e.stateCommissionApplicationToRestructureAsPublic.any (·.stamp ≤ 19871217)

def Existing10211 (e : ElectionHistory) :=
  e.publicOnDecember17 ∨ ∃ d : Date, d.stamp ≤ 19871217 ∧
    (e.proposedPublicSECRegistration = some d ∨ e.stateCommissionApplicationToRestructureAsPublic = some d)

theorem registration_by_deadline (e : ElectionHistory) : registered e ↔ Existing10211 e := by
  simp [registered,Existing10211,any_witness]; grind

def historyFrom (e : ElectionHistory) :=
  if registered e then min 19971231 ((e.newLine.map Date.stamp).getD 19971231) else 19871231

def LookBack (e : ElectionHistory) (d : Date) :=
  (¬Existing10211 e ∧ 19871231 < d.stamp) ∨
  (Existing10211 e ∧ (19971231 < d.stamp ∨ ∃ q, e.newLine = some q ∧ q.stamp < d.stamp))

theorem years_of_cohort (e : ElectionHistory) (d : Date) : historyFrom e < d.stamp ↔ LookBack e d := by
  rw [LookBack,←registration_by_deadline]
  cases r:registered e <;> cases h:e.newLine <;> simp [historyFrom,r,h]
  omega

def bindConsent (t : Date) (e : ElectionHistory) :=
  let barred := e.corporateUnderAWithOrWithoutC1.any fun yr => yr ≥ 1988 && yr < 1998
  Conform.grandfather
    ⟨registered e,!barred,e.consentAndElectionInFirstFederalYearAfter1997,
     e.federalRevocationEffective.any (·.stamp ≤ t.stamp), e.newLine.any (·.stamp ≤ t.stamp)⟩

def ElectedUntil (t : Date) (e : ElectionHistory) :=
  Existing10211 e ∧ (∀ i ∈ e.corporateUnderAWithOrWithoutC1, i ≤ 1987 ∨ i ≥ 1998) ∧
   e.consentAndElectionInFirstFederalYearAfter1997 ∧
   (∀ d, e.newLine = some d → t.stamp < d.stamp) ∧
   (∀ d, e.federalRevocationEffective = some d → t.stamp < d.stamp)

theorem first_effective_day (t : Date) (e : ElectionHistory) : bindConsent t e ↔ ElectedUntil t e := by
  have reached (q : Option Date) : q.any (·.stamp ≤ t.stamp) = false ↔
        (∀ d, q = some d → t.stamp < d.stamp) := by cases q <;> simp
  simp [bindConsent,Conform.grandfather,ElectedUntil,registration_by_deadline,reached]
  grind

theorem no_reinstatement (t : Date) (e : ElectionHistory) (d : Date)
    (rev : e.federalRevocationEffective = some d) (reached : d.stamp ≤ t.stamp) :
    bindConsent t e = false := by
  rw [Bool.eq_false_iff]
  intro attempt
  have before := (first_effective_day t e).mp attempt |>.2.2.2.2 d rev
  omega

def earlyStock : ElectionHistory := ⟨false,some ⟨1987,12,17⟩,none,none,[],true,none⟩

theorem shortened_lookback :
    historyFrom earlyStock = 19971231 ∧
    historyFrom {earlyStock with newLine := some ⟨1992,10,19⟩} = 19921019 ∧
    historyFrom {earlyStock with proposedPublicSECRegistration := some ⟨1987,12,18⟩} = 19871231 :=
    by decide +kernel

end Traded
end TaxLaw.CheckCorporate
