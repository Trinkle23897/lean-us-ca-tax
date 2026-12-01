import TaxLaw.CheckCaliforniaHistoricalWindow

namespace TaxLaw.CheckCalifornia
open Lean StateProcedureLaw Weather

def creditedEntries {α : Type} (allowed : α → Nat → Prop) : List α → Nat → Prop
  | [], n => n = 0
  | r::rs, n => ∃ v b, allowed r v ∧ creditedEntries allowed rs b ∧ b + v = n

theorem sumEntries_agree {α : Type} {cost : α → Nat} {law : α → Nat → Prop}
    (h : ∀ r n, cost r = n ↔ law r n) (rs : List α) (n : Nat) :
    (rs.map cost).sum = n ↔ creditedEntries law rs n := by
  induction rs generalizing n with
  | nil => simp [creditedEntries,eq_comm]
  | cons r rs ih =>
    rw [creditedEntries]
    simp [←h,←ih,Nat.add_comm]

def eligibleRecipient (a : Aid) : EducationShare → Prop
  | .other => True
  | .countyEducation => False
  | .communityCollege => ¬a.collegeExclusion
  | .school under42238h basicOnly => basicOnly ∧ ¬under42238h

theorem schoolFunding_agrees (a : Aid) (e : EducationShare) (n v : Nat) :
    fundable a (schoolRollPosting e v) = n ↔
      (eligibleRecipient a e ∧ n = v) ∨ (¬eligibleRecipient a e ∧ n = 0) := by
  cases e <;> simp [fundable,schoolRollPosting,eligibleRecipient,basicStateAidSchool] <;> grind

structure GrantSchedule where
  program : Aid
  requires170a1 : Bool
  /-- Explicitly different base for the second sentence of §§195.130, 195.133. -/
  excessYear : Option Nat

def grantEntry (s : GrantSchedule) (d : DeclaredDisaster) (fy : Nat) (actual : Bool) (r : DisasterRevenueEntry) :=
  if r.fiscalStart != fy || r.roll == .other || !r.reassessed170 || (s.requires170a1 && !r.subdivisionA1) ||
      !disasterAsset false (r.property.lastDamaged.year < 2004) d r.property then 0
  else fundable s.program (schoolRollPosting r.recipient (if actual then r.actualCents else r.estimatedCents))

def creditableLoss (s : GrantSchedule) (d : DeclaredDisaster) (fy : Nat) (r : DisasterRevenueEntry) : Prop :=
  eligibleRecipient s.program r.recipient ∧
  r.fiscalStart = fy ∧ r.roll ∈ [DisasterRevenueRoll.regularSecured,.supplemental] ∧
  entitledProperty false (r.property.lastDamaged.year < 2004) d r.property ∧ r.reassessed170 ∧
  (s.requires170a1 → r.subdivisionA1)

def lostRevenue (s : GrantSchedule) (d : DeclaredDisaster) (fy : Nat) (actual : Bool)
    (r : DisasterRevenueEntry) (n : Nat) : Prop :=
  (creditableLoss s d fy r ∧ (actual → n = r.actualCents) ∧ (¬actual → n = r.estimatedCents)) ∨
  (¬creditableLoss s d fy r ∧ n = 0)

theorem grantEntry_agrees (s : GrantSchedule) (d : DeclaredDisaster) (fy : Nat) (ac : Bool)
    (r : DisasterRevenueEntry) (n : Nat) : grantEntry s d fy ac r = n ↔ lostRevenue s d fy ac r n := by
  unfold grantEntry lostRevenue creditableLoss
  have hr : (r.roll ≠ .other ↔ r.roll ∈ [DisasterRevenueRoll.regularSecured,.supplemental]) := by
    cases r.roll <;> simp
  simp only [← hr,← asset_agrees]
  split <;> simp_all [schoolFunding_agrees] <;> grind

structure CountyGrantLedger where
  county : String
  fiscalStart : Nat
  groups : List DisasterRollGroup
  deriving Repr, ToJson, FromJson

def grantGroup (a : Aid) (x : CountyGrantLedger) (g : DisasterRollGroup) : Bool :=
  a.eligible.any (withinGrant a x.county x.fiscalStart g)

def listedGroup (a : Aid) (x : CountyGrantLedger) (g : DisasterRollGroup) : Prop :=
  ∃ w ∈ a.eligible, scheduledCounty a x.county x.fiscalStart g w

theorem grantGroup_agrees (a : Aid) (x : CountyGrantLedger) (g : DisasterRollGroup) :
    grantGroup a x g = true ↔ listedGroup a x g := by
  simp [grantGroup,listedGroup,withinGrant_agrees]

def countyClaim (a : Aid) (x : CountyGrantLedger) : Bool := x.groups.any (grantGroup a x)

def disasterCounty (a : Aid) (x : CountyGrantLedger) : Prop := ∃ g ∈ x.groups, listedGroup a x g

theorem countyClaim_agrees (a : Aid) (x : CountyGrantLedger) :
    countyClaim a x = true ↔ disasterCounty a x := by simp [countyClaim,disasterCounty,grantGroup_agrees]

theorem noCurrentFiscalAwards (a : Aid) (x : CountyGrantLedger) (newYear : 2024 ≤ x.fiscalStart)
    (historical : ∀ w ∈ a.eligible, w.fiscalStart < 2024) : ¬disasterCounty a x := by
  rintro ⟨g,_,w,mem,h⟩
  have := historical w mem
  unfold scheduledCounty at h
  grind

def groupLoss (s : GrantSchedule) (x : CountyGrantLedger) (fy : Nat) (actual : Bool) (g : DisasterRollGroup) : Nat :=
  if grantGroup s.program x g then
    (g.losses.map (grantEntry s g.episode.disaster fy actual)).sum
  else 0

def permittedAreaLoss (s : GrantSchedule) (x : CountyGrantLedger) (fy : Nat) (actual : Bool)
    (g : DisasterRollGroup) (n : Nat) : Prop :=
  (listedGroup s.program x g ∧ creditedEntries (lostRevenue s g.episode.disaster fy actual) g.losses n) ∨
   (¬listedGroup s.program x g ∧ n = 0)

theorem groupLoss_agrees (s : GrantSchedule) (x : CountyGrantLedger) (fy : Nat) (ac : Bool)
    (g : DisasterRollGroup) (n : Nat) : groupLoss s x fy ac g = n ↔ permittedAreaLoss s x fy ac g n := by
  unfold groupLoss permittedAreaLoss
  rw [←grantGroup_agrees,←sumEntries_agree (grantEntry_agrees s g.episode.disaster fy ac)]
  grind

def rollLoss (s : GrantSchedule) (x : CountyGrantLedger) (fy : Nat) (actual : Bool) : Nat :=
  (x.groups.map (groupLoss s x fy actual)).sum

def countyRevenue (s : GrantSchedule) (x : CountyGrantLedger) (fy : Nat) (actual : Bool) (n : Nat) : Prop :=
  creditedEntries (permittedAreaLoss s x fy actual) x.groups n

theorem rollLoss_agrees (s : GrantSchedule) (x : CountyGrantLedger) (fy : Nat) (ac : Bool) (n : Nat) :
    rollLoss s x fy ac = n ↔ countyRevenue s x fy ac n :=
  sumEntries_agree (groupLoss_agrees s x fy ac) x.groups n

end TaxLaw.CheckCalifornia
