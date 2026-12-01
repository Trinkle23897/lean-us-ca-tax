import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalKin

namespace TaxLaw.CheckFederalDependence
open Lean StatutoryCheck

open OrdinaryBase CheckFederalSupport CheckFederalKin

structure Family where
  subject : Person
  home : Home
  otherTaxpayers : List Rival
  separatedParents : Option Parents
  purpose : Purpose152
  deriving Repr, ToJson, FromJson

def rivals (x : Family) := x.otherTaxpayers.filter (competes x.subject x.purpose)

def otherQualifies (x : Family) : Prop :=
  ∃ r ∈ x.otherTaxpayers, r.filing = .otherwise ∧ testsC x.subject r.household x.purpose false

def winsAll (x : Family) : Prop :=
  ∀ r ∈ x.otherTaxpayers, r.filing = .otherwise → testsC x.subject r.household x.purpose false →
    superior x.home r

theorem alternatives_exact (x : Family) :
    ((rivals x).isEmpty = true ↔ ¬ otherQualifies x) ∧
    ((rivals x).all (fun r => outranks x.home r == some true) = true ↔ winsAll x) := by
  simp [rivals,competes,otherQualifies,winsAll,List.filter_eq_nil_iff,←child_exact,priority_exact]
  grind

def group (x : Family) :=
  byAgreement x.home.support x.home.linkToEither x.subject.study && (rivals x).isEmpty &&
    !child x.subject x.home x.purpose false && possibleRelative x.subject x.home

def costs (x : Family) := shares x.home.support x.home.linkToEither x.subject.study

def arrangedSupport (x : Family) : Prop :=
  testsD x.subject x.home ∧ ¬testsC x.subject x.home x.purpose false ∧ ¬otherQualifies x ∧
  x.home.support.form2120Attached ∧ ParentLaw.SecuredByGroup (costs x)

theorem group_exact (x : Family) : group x = true ↔ arrangedSupport x := by
  simp only [group, costs, arrangedSupport, Bool.and_eq_true, Bool.not_eq_true',
    ←child_exact, relative_exact, (alternatives_exact x).1, agreement_exact]
  grind

-- The §152(e)(5) bar can arise on a third person's Form 2120
-- even when the parent seeking the transfer did not file that form.
def anotherGroup (x : Family) :=
  !child x.subject x.home x.purpose false && (rivals x).isEmpty &&
    x.otherTaxpayers.any (fun r =>
      let k := r.household
      r.filing == .otherwise && allowed x.subject k && possibleRelative x.subject k &&
        byAgreement k.support k.linkToEither x.subject.study)

def otherArranged (x : Family) : Prop :=
  ¬testsC x.subject x.home x.purpose false ∧ ¬otherQualifies x ∧
  ∃ r ∈ x.otherTaxpayers, r.filing = .otherwise ∧ allowed x.subject r.household ∧
    testsD x.subject r.household ∧ r.household.support.form2120Attached ∧
    ParentLaw.SecuredByGroup (shares r.household.support r.household.linkToEither x.subject.study)

theorem other_group_exact (x : Family) : anotherGroup x = true ↔ otherArranged x := by
  simp only [anotherGroup, otherArranged, Bool.and_eq_true, Bool.not_eq_true',
    List.any_eq_true, beq_iff_eq, ←child_exact, relative_exact, (alternatives_exact x).1,
    agreement_exact, and_assoc]
  grind

def parentDatesOK (p : Parents) :=
  p.physicalCustodyRightDays ≤ 365 && p.a.qualifyingNights ≤ 365 && p.b.qualifyingNights ≤ 365 &&
    p.a.qualifyingDays ≤ 365 && p.b.qualifyingDays ≤ 365

def complete (x : Family) :=
  validPerson x.subject && validHome x.home && x.otherTaxpayers.all validRival &&
    x.separatedParents.all (fun p => parentDatesOK p && (p.role == .someoneElse || parent x.home))

inductive Allocation where
  | followGeneralRule | taking | releasedToOther | establishCustodian | attachRevocation
  deriving Repr, DecidableEq

def revoked (p : Parents) :=
  match p.basis with
  | .current d => properDocument d.writing && d.signedUnconditionalNonclaimDesignatesOtherAndYear &&
    d.revocationCovers2025AndReasonableWrittenNoticeYear.any (· < 2025)
  | _ => false

def resolve (p : Parents) (firstHasCustody : Bool) : Allocation :=
  let custodian := if firstHasCustody then Claimant.parentA else .parentB
  let receiver := if firstHasCustody then Claimant.parentB else .parentA
  if released p.basis (if firstHasCustody then p.b else p.a) then
    if p.role == receiver then .taking else .releasedToOther
  else if revoked p && p.role == custodian && !p.revocationCopyAttachedByCustodian then .attachRevocation
  else .followGeneralRule

noncomputable def holder (p : Parents) (a : Bool) : Allocation := by
  classical
  exact if hasWriting p.basis (if a then p.b else p.a) then
    if (p.role = .parentA ∧ ¬a) ∨ (p.role = .parentB ∧ a) then .taking else .releasedToOther
  else if ¬p.revocationCopyAttachedByCustodian ∧ revoked p ∧
      ((p.role = .parentA ∧ a) ∨ (p.role = .parentB ∧ ¬a)) then .attachRevocation else .followGeneralRule

theorem holder_exact (p : Parents) (a : Bool) : resolve p a = holder p a := by
  cases a <;> simp [resolve,holder,← released_exact, and_comm]

def usesRelease (purpose : Purpose152) :=
  purpose != .care && purpose != .earnedCredit && purpose != .filingStatus

-- If the answer agrees for both parents, tied nights and AGIs are immaterial.
def assign (x : Family) : Allocation :=
  match x.separatedParents with
  | none => .followGeneralRule
  | some p =>
    if !usesRelease x.purpose || !eligible p (group x || anotherGroup x) then .followGeneralRule
    else match custody p with
      | some a => resolve p a
      | none => if resolve p true = resolve p false then resolve p true else .establishCustodian

noncomputable def assignment (x : Family) : Allocation := by
  classical
  exact match x.separatedParents with
  | none => .followGeneralRule
  | some p =>
    if usesRelease x.purpose ∧ parental p (decide (arrangedSupport x ∨ otherArranged x)) then
      if primary p.a p.b then holder p true
      else if primary p.b p.a then holder p false
      else if holder p true = holder p false then holder p true else .establishCustodian
    else .followGeneralRule

theorem assignment_exact (x : Family) : assign x = assignment x := by
  cases k : x.separatedParents with
  | none => simp [assign,assignment,k]
  | some p =>
    classical
    have t := custody_exact p
    have g : decide (arrangedSupport x ∨ otherArranged x) = (group x || anotherGroup x) := by
      simp [←group_exact, ←other_group_exact]
    simp only [assign,assignment,k,g,← parents_exact,← holder_exact,← t.1,← t.2]
    cases custody p with
    | none => simp; grind
    | some u => cases u <;> simp <;> grind

inductive Status where
  | notDependent | child | relative | childByRelease | relativeByRelease | multipleSupport
  | childMissing | relativeMissing
  deriving Repr, DecidableEq, ToJson

def Status.isChild : Status → Bool
  | .child | .childByRelease | .childMissing => true
  | _ => false

def childAnswer (x : Family) : Outcome Status :=
  if (missing x.subject x.home x.purpose).1 then .special .childMissing else .ordinary .child

def unresolved := "§152(c)(4) 多人完全并列。需要核对各家实际申报和对该案适用的优先规则。"

def priority (x : Family) : Outcome Status :=
  if (rivals x).any (fun r => outranks x.home r == some false) then .ordinary .notDependent
  else if (rivals x).all (fun r => outranks x.home r == some true) then childAnswer x
  else .needs unresolved

def defeated (x : Family) : Prop :=
  ∃ r ∈ x.otherTaxpayers, r.filing = .otherwise ∧ testsC x.subject r.household x.purpose false ∧
    outranks x.home r = some false

noncomputable def priorityRule (x : Family) : Outcome Status := by
  classical
  exact if winsAll x then childAnswer x
    else if defeated x then .ordinary .notDependent else .needs unresolved

theorem contest_exact (x : Family) : priority x = priorityRule x := by
  have lost : (rivals x).any (fun r => outranks x.home r == some false) = true ↔ defeated x := by
    simp [rivals,competes,defeated,child_exact,and_assoc]
  have exclusive : ¬ (defeated x ∧ winsAll x) := by
    rintro ⟨⟨r,e,f,c,k⟩,w⟩
    have h := (priority_exact _ _).mpr (w r e f c)
    simp [h] at k
  simp only [priority, priorityRule, ←(alternatives_exact x).2, ←lost] at *
  grind

def claim (x : Family) (a : Allocation) : Outcome Status :=
  match a with
  | .establishCustodian => .needs "§152(e) 需确定哪位父母有监护权。"
  | .releasedToOther => .special .notDependent
  | .taking =>
    if child x.subject x.home x.purpose true then .special .childByRelease
    else if (rivals x).isEmpty && possibleRelative x.subject x.home then .special .relativeByRelease
    else .ordinary .notDependent
  | .followGeneralRule | .attachRevocation =>
    if child x.subject x.home x.purpose false then priority x
    else if (missing x.subject x.home x.purpose).2 then .special .relativeMissing
    else if group x then .special .multipleSupport
    else if (rivals x).isEmpty && possibleRelative x.subject x.home &&
        2*(costs x).mine > (costs x).total then .ordinary .relative
    else .ordinary .notDependent

def prescribedClaim (x : Family) (a : Allocation) (y : Outcome Status) : Prop :=
  let c := testsC x.subject x.home x.purpose (a == .taking)
  let r := testsD x.subject x.home ∧ ¬otherQualifies x
  let supports := (costs x).total / 2 < (costs x).mine
  let held := (missing x.subject x.home x.purpose).2 = true
  match a with
  | .establishCustodian => y = .needs "§152(e) 需确定哪位父母有监护权。"
  | .releasedToOther => y = .special .notDependent
  | .taking =>
    (c ∧ y = .special .childByRelease) ∨ (¬c ∧ r ∧ y = .special .relativeByRelease) ∨
    (¬c ∧ ¬r ∧ y = .ordinary .notDependent)
  | .followGeneralRule | .attachRevocation =>
    (c ∧ y = priorityRule x) ∨ (¬c ∧
      ((held ∧ y = .special .relativeMissing) ∨
        (¬held ∧ ((arrangedSupport x ∧ y = .special .multipleSupport) ∨
          (¬arrangedSupport x ∧ ((r ∧ supports ∧ y = .ordinary .relative) ∨
            (¬(r ∧ supports) ∧ y = .ordinary .notDependent)))))))

theorem claim_exact (x : Family) (a : Allocation) (y : Outcome Status) :
    claim x a = y ↔ prescribedClaim x a y := by
  cases a <;> simp only [claim,prescribedClaim,contest_exact,Bool.and_eq_true,decide_eq_true_eq,
    ←child_exact,←relative_exact,←group_exact,←(alternatives_exact x).1] <;> grind

-- Reg. §1.152-4(e)(3)(iii) conditions the attachment duty on
-- actually claiming a child because of a revocation.
def revocationCopy := "按 Reg. 1.152-4(e)(3) 附撤回副本，并保留送达证据。"

def claims : Outcome Status → Bool
  | .ordinary s | .special s => s != .notDependent
  | .outside | .needs _ => false

def decision (x : Family) (a : Allocation) : Outcome Status :=
  let c := claim x a
  if a == .attachRevocation && claims c then .needs revocationCopy else c

def prescription (x : Family) (a : Allocation) (y : Outcome Status) : Prop :=
  ∃ c, prescribedClaim x a c ∧
    ((a = .attachRevocation ∧ claims c ∧ y = .needs revocationCopy) ∨
     ((a ≠ .attachRevocation ∨ ¬claims c) ∧ y = c))

theorem decision_exact (x : Family) (a : Allocation) (y : Outcome Status) :
    decision x a = y ↔ prescription x a y := by
  simp only [decision,prescription,←claim_exact,exists_eq_left']
  grind

def records := "核对 2025 年出生、逝世、学习月份、居住与监护天数、竞争申报身份。"

def run (x : Family) : Outcome Status :=
  if !allowed x.subject x.home then .ordinary .notDependent
  else if !complete x then .needs records
  else decision x (assign x)

def law (x : Family) (y : Outcome Status) : Prop :=
  (¬admitted x.subject x.home ∧ y = .ordinary .notDependent) ∨
  (admitted x.subject x.home ∧
    ((¬complete x ∧ y = .needs records) ∨ (complete x ∧ prescription x (assignment x) y)))

theorem agrees (x : Family) (y : Outcome Status) : run x = y ↔ law x y := by
  simp only [run, law, ← admitted_exact, ← assignment_exact, ← decision_exact]
  grind

def unimpeded : Disability := ⟨false,false,false,0,false⟩
def youth : Person := ⟨⟨2009,1,1⟩,none,.citizen,.noJoint,unimpeded,unimpeded,⟨[],[]⟩,0,[]⟩
def parentHouse : Home :=
  ⟨⟨1978,4,21⟩,none,.childLine .byBirth 0,365,365,true,false,false,true,[],4200000,
    ⟨2000000,0,0,[],0,false,[],false⟩,none⟩
def family : Family := ⟨youth,parentHouse,[],none,.dependency⟩

def dependency : Rule := rule law run agrees family


def split (missingCopy : Bool) : Parents :=
  ⟨⟨⟨800000,false,0⟩,115,115,4200000,false⟩,⟨⟨1200000,false,0⟩,250,250,6600000,false⟩,
    .parentA,.decree,0,365,false,
    .current ⟨.form8332OrSinglePurposeEquivalent,true,!missingCopy,none⟩,false⟩

def father (missingCopy : Bool) : Family :=
  { family with
    home := {parentHouse with
      memberAllYear := false, togetherDaysIncludingTemporaryAbsences := 115,
      support := {parentHouse.support with filerCents := 800000, others := [⟨1200000,true,false⟩]}}
    otherTaxpayers := [⟨{parentHouse with
      agiCents := 6600000, memberAllYear := false, togetherDaysIncludingTemporaryAbsences := 250,
      support := {parentHouse.support with filerCents := 1200000, others := [⟨800000,true,false⟩]}},
      .otherwise,missingCopy⟩]
    separatedParents := some (split missingCopy) }

theorem transfer_purpose_and_copy :
    run (father false) = .special .childByRelease ∧
    run (father true) = .ordinary .notDependent ∧
    run {(father false) with purpose := .filingStatus} = .ordinary .notDependent := by decide +kernel

def scholar (months : List Nat) : Family :=
  { family with
    subject := { youth with born := ⟨2002,1,1⟩, study := ⟨months,[]⟩, ordinaryGrossCents := 630000 }
    home := {parentHouse with support :=
      { parentHouse.support with
        ownCents := 2000000, educationalGrantSpentCents := 2200000,
        grantOtherwiseOwn := true } } }

theorem study_and_equal_support :
    run (scholar [2,3,4,9,10]) = .ordinary .child ∧
    run (scholar [2,3,4,9,9]) = .ordinary .notDependent ∧
    age youth = 16 := by decide +kernel

def grandparent (e : Int) : Family :=
  { family with
    home := { parentHouse with
      taxpayerBorn := ⟨1952,1,5⟩, linkToEither := .childLine .byBirth 1,
      support := {parentHouse.support with filerCents := 0, others := [⟨2000000,true,false⟩]},
      agiCents := e }
    otherTaxpayers := [⟨parentHouse,.otherwise,false⟩] }

theorem parent_declines :
    run (grandparent 4200000) = .ordinary .notDependent ∧
    run (grandparent 4200001) = .ordinary .child ∧
    run {(grandparent 4200001) with otherTaxpayers := [⟨parentHouse,.otherwise,true⟩]} =
      .ordinary .notDependent := by decide +kernel

def elder (ownShare : Nat) (waiver : Bool) : Family :=
  { family with
    subject := {youth with born := ⟨1952,4,2⟩, ordinaryGrossCents := 519999 }
    home := {parentHouse with
      linkToEither := .parent,
      support := ⟨ownShare,0,0,[],0,false,[⟨450000,true,waiver⟩,⟨550000-ownShare,true,true⟩],true⟩} }

theorem elderly_support_and_waivers :
    run (elder 100000 true) = .ordinary .notDependent ∧
    run (elder 100001 true) = .special .multipleSupport ∧
    run (elder 100001 false) = .ordinary .notDependent ∧
    run {(elder 100001 true) with subject :=
      {(elder 100001 true).subject with ordinaryGrossCents := 520000}} = .ordinary .notDependent := by
  decide +kernel

def legacy (otherPays : Nat) :=
  { (split false) with
    a := { (split false).a with costCents := ⟨otherPays,false,0⟩ }
    basis := .prior ⟨true,1984,true,false⟩ }

def revoke (notice : Nat) : Parents :=
  {(split false) with
    role := .parentB
    basis := .current ⟨.form8332OrSinglePurposeEquivalent,true,true,some notice⟩}

theorem instruments_and_notice :
    resolve (legacy 59999) false = .followGeneralRule ∧
    resolve (legacy 60000) false = .taking ∧
    resolve (revoke 2024) false = .attachRevocation ∧
    resolve (revoke 2025) false = .releasedToOther := by decide +kernel

def adultRevocation (income : Nat) (copy : Bool) : Family :=
  {family with
    subject := {youth with born := ⟨2006,1,1⟩,ordinaryGrossCents := income}
    home := {parentHouse with
      togetherDaysIncludingTemporaryAbsences := 250,memberAllYear := false,agiCents := 6600000
      support := {parentHouse.support with filerCents := 1200000,others := [⟨800000,true,false⟩]}}
    separatedParents := some {(revoke 2024) with revocationCopyAttachedByCustodian := copy}
    otherTaxpayers := [⟨(father false).home,.otherwise,false⟩] }

theorem revocation_when_claiming :
    run (adultRevocation 520000 false) = .ordinary .notDependent ∧
    run (adultRevocation 519999 false) = .needs revocationCopy ∧
    run (adultRevocation 519999 true) = .ordinary .relative := by decide +kernel

def overnights : Parents :=
  { (split false) with
    a := { (split false).a with qualifyingDays := 245, fewerNightsBecauseOfNightWork := true }
    b := { (split false).b with qualifyingDays := 120 } }

theorem night_work_changes_custody :
    custody (split false) = some false ∧ custody overnights = some true := by decide +kernel

theorem unavailable_tiebreaker :
    run {family with otherTaxpayers := [⟨parentHouse,.otherwise,true⟩]} = .needs unresolved ∧
    run {family with otherTaxpayers := [⟨parentHouse,.otherwise,false⟩]} = .ordinary .child := by
  decide +kernel

-- Both parents decline the untransferred benefits. The noncustodial
-- parent's attachment applies to the dependency claim alone.
def thirdHousehold (copyMissing : Bool) (purpose : Purpose152) : Family :=
  let g := grandparent 7500000
  let p := father copyMissing
  let parents := { (split copyMissing) with role := .someoneElse }
  { g with
    home := {g.home with togetherDaysIncludingTemporaryAbsences := 250, memberAllYear := false}
    otherTaxpayers := p.otherTaxpayers.map (fun r => {r with claimsUniformChildBenefit := false}) ++
      [⟨p.home,.otherwise,false⟩]
    separatedParents := some parents, purpose }

theorem grandparent_and_signed_release :
    run (thirdHousehold false .dependency) = .special .notDependent ∧
    run (thirdHousehold false .filingStatus) = .ordinary .child ∧
    run (thirdHousehold false .earnedCredit) = .ordinary .child ∧
    run (thirdHousehold true .dependency) = .ordinary .child := by decide +kernel

-- Age 19, no student status. Assume the parents still have physical
-- custody rights under governing state law.
def thirdAgreement (attached : Bool) : Family :=
  let f := father false
  let s := split false
  let g := (thirdHousehold false .dependency).home
  let mother := { parentHouse with
    togetherDaysIncludingTemporaryAbsences := 250, memberAllYear := false
    agiCents := s.b.agiCents, support := { f.home.support with
      filerCents := 300000, others := [⟨300000,true,false⟩, ⟨400000,true,false⟩] } }
  let grandma := { g with support := { g.support with
    filerCents := 400000
    others := [⟨300000,true,true⟩, ⟨300000,true,true⟩], form2120Attached := attached } }
  { f with
    subject := { youth with born := ⟨2006,1,1⟩ }
    home := { f.home with support := mother.support }
    otherTaxpayers := [⟨mother,.otherwise,false⟩,⟨grandma,.otherwise,false⟩]
    separatedParents := some { s with
      nonparentSupportCents := 400000
      a := { s.a with costCents := ⟨300000,false,0⟩ }
      b := { s.b with costCents := ⟨300000,false,0⟩ } } }

theorem third_agreement_bars_transfer :
    run (thirdAgreement true) = .ordinary .notDependent ∧
    run (thirdAgreement false) = .special .relativeByRelease ∧
    assign {(thirdAgreement false) with separatedParents :=
      (thirdAgreement false).separatedParents.map (fun s => {s with otherMultipleSupportClaimant := true})}
      = .followGeneralRule := by decide +kernel

end TaxLaw.CheckFederalDependence
