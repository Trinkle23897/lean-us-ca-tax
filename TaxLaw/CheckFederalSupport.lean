import TaxLaw.StatutoryCheck
import TaxLaw.TieOfClaims

namespace TaxLaw.CheckFederalSupport
open Lean StatutoryCheck

open OrdinaryBase PersonalCredit

-- Amount the payment would otherwise supply for this person's support.
-- Old instruments keep the pre-TCJA treatment absent an express election.
structure Transfer where
  supportCents : Nat
  instrumentYear : Nat
  expressAdoptionAfter2018 : Bool
  includedUnderFormer71Or682 : Bool
  terms : SpousalPayment
  deriving Repr, ToJson, FromJson

def attributed (p : Transfer) :=
  if p.instrumentYear < 2019 && !p.expressAdoptionAfter2018 then
    if p.includedUnderFormer71Or682 then 0 else p.supportCents
  else paidForSupport p.terms p.supportCents

def disallowed (p : Transfer) : Prop :=
  if 2018 < p.instrumentYear ∨ p.expressAdoptionAfter2018 then
    p.terms.cash ∧ p.terms.forSpouseUnder121d3CInstrument ∧
    (p.terms.legallySeparatedUnderDecree → ¬ p.terms.sameHouseholdWhenPaid) ∧
    ¬ p.terms.liabilityAfterDeathIncludingSubstitute
  else p.includedUnderFormer71Or682

theorem payment_exact (p : Transfer) (v : Nat) :
    attributed p = v ↔ (disallowed p ∧ v = 0) ∨ (¬disallowed p ∧ v = p.supportCents) := by
  simp only [attributed, disallowed, paidForSupport, alimony152, validHouseholds,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  grind

-- Other contributors have one entry each, after the same attribution
-- rules. An excluded alimony payment actually spent by the recipient
-- appears with that recipient. Never count the same cost twice.
structure Ledger where
  filerCents : Nat
  ownCents : Nat
  remarriedParentsSpouseCents : Nat
  payments : List Transfer
  educationalGrantSpentCents : Nat
  grantOtherwiseOwn : Bool
  others : List Contributor
  form2120Attached : Bool
  deriving Repr, ToJson, FromJson

def own (s : Ledger) (l : Link) (m : Study) :=
  s.ownCents + if s.grantOtherwiseOwn then scholarshipSupport l m s.educationalGrantSpentCents else 0

def mine (s : Ledger) (l : Link) :=
  s.filerCents + (s.payments.map attributed).sum +
    if directChild l then s.remarriedParentsSpouseCents else 0

def shares (s : Ledger) (l : Link) (m : Study) : Shares :=
  let outsideGrant := if s.grantOtherwiseOwn then 0 else scholarshipSupport l m s.educationalGrantSpentCents
  let other := [⟨own s l m,false,false⟩, ⟨outsideGrant,false,false⟩] ++ s.others
  ⟨mine s l + (other.map (·.support)).sum,mine s l,other⟩

def byAgreement (s : Ledger) (l : Link) (m : Study) :=
  s.form2120Attached && multiple (shares s l m)

theorem costs_add_up (s : Ledger) (l : Link) (m : Study) :
    (shares s l m).total = mine s l + s.ownCents + (s.others.map (·.support)).sum +
      (if directChild l ∧ 5 ≤ (studyMonths m).length then 0 else s.educationalGrantSpentCents) := by
  cases h : s.grantOtherwiseOwn <;> simp [shares, own, h, scholarshipSupport, studying] <;> omega

theorem agreement_exact (s : Ledger) (l : Link) (m : Study) :
    byAgreement s l m = true ↔ s.form2120Attached ∧ ParentLaw.SecuredByGroup (shares s l m) := by
  have p := ParentLaw.group_support (shares s l m) true
  simp [ParentLaw.testAgreement] at p
  have h : fullSupport (shares s l m) = true ↔ 0 < (shares s l m).total := by
    simp [fullSupport, shares]
  have e : ParentLaw.SecuredByGroup (shares s l m) → 0 < (shares s l m).total := by
    unfold ParentLaw.SecuredByGroup
    omega
  simp only [byAgreement, Bool.and_eq_true]
  grind [multiple]

def gross (ordinary : Nat) (d : Disability) (ws : List Workshop) :=
  ordinary + ((ws.filter (!disregard152 d ·)).map (·.amount)).sum

noncomputable def counted (d : Disability) (w : Workshop) : Nat := by
  classical
  exact if permanent22 d ∧ w.schoolForAlleviatingDisability ∧
    (w.operator = .charity true ∨ w.operator = .statePossessionOrSubdivision ∨
      w.operator = .federal ∨ w.operator = .districtOfColumbia) ∧
    w.medicalCareAvailabilityPrincipalReason ∧ w.incomeSolelyFromActivitiesIncidentToThatCare
    then 0 else w.amount

theorem gross_exact (base : Nat) (d : Disability) (ws : List Workshop) :
    gross base d ws = base + (ws.map (counted d)).sum := by
  have item (w : Workshop) : counted d w = if disregard152 d w then 0 else w.amount := by
    cases k : w.operator <;> simp [counted, disregard152, workshopSchool, entitlement501, k, and_assoc]
  unfold gross
  induction ws with
  | nil => simp
  | cons w ws ih =>
    cases e : disregard152 d w <;> simp [item, e] <;> omega

inductive Claimant where
  | parentA | parentB | someoneElse
  deriving Repr, ToJson, FromJson, DecidableEq
structure ParentRecord where
  costCents : CostParent
  qualifyingNights : Nat
  qualifyingDays : Nat
  agiCents : Int
  fewerNightsBecauseOfNightWork : Bool
  deriving Repr, ToJson, FromJson
structure Parents where
  a : ParentRecord
  b : ParentRecord
  role : Claimant
  separated : Separation152
  nonparentSupportCents : Nat
  physicalCustodyRightDays : Nat
  otherMultipleSupportClaimant : Bool
  basis : CustodyBasis
  revocationCopyAttachedByCustodian : Bool
  deriving Repr, ToJson, FromJson

def nightWork (a b : ParentRecord) :=
  a.fewerNightsBecauseOfNightWork && a.qualifyingDays > b.qualifyingDays &&
    a.qualifyingNights ≤ b.qualifyingNights

def custody (p : Parents) :=
  custodianA p.a.qualifyingNights p.b.qualifyingNights p.a.agiCents p.b.agiCents
    (if nightWork p.a p.b then some true else if nightWork p.b p.a then some false else none)

def primary (a b : ParentRecord) : Prop :=
  nightWork a b ∨ (¬nightWork b a ∧
    (b.qualifyingNights < a.qualifyingNights ∨
      (a.qualifyingNights = b.qualifyingNights ∧ b.agiCents < a.agiCents)))

theorem custody_exact (p : Parents) :
    (custody p = some true ↔ primary p.a p.b) ∧
    (custody p = some false ↔ primary p.b p.a) := by
  have days : ¬(nightWork p.a p.b ∧ nightWork p.b p.a) := by simp [nightWork]; omega
  simp only [custody, custodianA, primary]
  by_cases a : nightWork p.a p.b <;> by_cases b : nightWork p.b p.a <;>
    simp [a,b,Kin.priority,Kin.prefer] <;> grind

def eligible (p : Parents) (byGroup : Bool) :=
  common152e ⟨p.separated,p.a.costCents,p.b.costCents,p.nonparentSupportCents,
     p.physicalCustodyRightDays,p.otherMultipleSupportClaimant || byGroup⟩

def parental (p : Parents) (byGroup : Bool) : Prop :=
  let pair := forChild p.a.costCents + forChild p.b.costCents
  p.separated ≠ .none ∧ 2 * pair > pair + p.nonparentSupportCents ∧
  365 < 2*p.physicalCustodyRightDays ∧ p.physicalCustodyRightDays ≤ 365 ∧
  p.otherMultipleSupportClaimant = false ∧ byGroup = false

theorem parents_exact (p : Parents) (g : Bool) : eligible p g = true ↔ parental p g := by
  simp only [eligible, common_requirements, parental, Bool.or_eq_false_iff]
  grind

-- CustodyRecords.oldRelease uses dollars. Here the ledger is in cents.
def released (b : CustodyBasis) (other : ParentRecord) :=
  match b with
  | .noRelease => false
  | .current d => attached152 d
  | .prior w => oldInstrument w && 60000 ≤ forChild other.costCents

def hasWriting (b : CustodyBasis) (other : ParentRecord) : Prop :=
  match b with
  | .noRelease => False
  | .current d =>
    properDocument d.writing ∧ d.signedUnconditionalNonclaimDesignatesOtherAndYear ∧
    d.attachedThisYear ∧ ∀ n ∈ d.revocationCovers2025AndReasonableWrittenNoticeYear, 2025 ≤ n
  | .prior w =>
    w.decreeOrWrittenAgreement ∧ w.executionYear ≤ 1984 ∧
    w.givesOther151OnJanuary11985AndThisYear ∧ ¬ w.modifiedToDisapplyAfter1984 ∧
    forChild other.costCents / 100 ≥ 600

theorem released_exact (b : CustodyBasis) (p : ParentRecord) :
    released b p = true ↔ hasWriting b p := by
  cases b with
  | noRelease => simp [released,hasWriting]
  | current d =>
    cases n : d.revocationCovers2025AndReasonableWrittenNoticeYear <;>
      simp [released,hasWriting,attached152,signed8332,n] <;> grind
  | prior w => simp [released,hasWriting,oldInstrument]; grind

end TaxLaw.CheckFederalSupport
