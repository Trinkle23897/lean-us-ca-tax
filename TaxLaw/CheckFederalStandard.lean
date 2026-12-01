import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalSenior

namespace TaxLaw.CheckFederalStandard
open Lean StatutoryCheck

open California (Date)
open TaxCode.Individual (Filing)
open CheckFederalSenior
open Definitions (Sight)

-- 26 CFR 1.63-1. The change request reverses the original choice.
-- Assessment consent covers deficiencies attributable to that change,
-- even if otherwise barred. The change does not extend §6511.
structure Change where
  amendedReturnFiled : Bool
  taxpayer7122 : Bool
  spouse7122ForCorrespondingYear : Bool
  consistentAmendedSpouseReturn : Bool
  bothSignedDeficiencyConsent : Bool
  consentFiledWithProperDirector : Bool
  assessmentPeriodAgreed : Bool
  deriving Repr, ToJson, FromJson

def accepted (spouseFiledSeparately : Bool) (c : Change) :=
  c.amendedReturnFiled && !c.taxpayer7122 && !c.spouse7122ForCorrespondingYear &&
    (!spouseFiledSeparately || (c.consistentAmendedSpouseReturn && c.bothSignedDeficiencyConsent &&
      c.consentFiledWithProperDirector && c.assessmentPeriodAgreed))

def validChange (separate : Bool) (c : Change) : Prop :=
  c.taxpayer7122 = false ∧ c.spouse7122ForCorrespondingYear = false ∧
  c.amendedReturnFiled = true ∧ (separate = true → c.consistentAmendedSpouseReturn = true ∧
    c.bothSignedDeficiencyConsent = true ∧ c.consentFiledWithProperDirector = true ∧ c.assessmentPeriodAgreed = true)

theorem consent_exact (b : Bool) (c : Change) : accepted b c = true ↔ validChange b c := by
  cases b <;> simp [accepted,validChange] <;> grind

-- The amounts are after the limits of the authorizing provisions.
-- The casualty figure is only §165(h)(6)(B). Ordinary casualty
-- deductions and itemizer gifts go with the remaining items.
structure Deductions where
  section199ACents : Nat
  tips224Cents : Nat
  overtime225Cents : Nat
  interest163h4Cents : Nat
  qualifiedNetDisaster165h6BCents : Nat
  remainingItemizedCents : Nat
  deriving Repr, ToJson, FromJson

structure Return where
  persons : Profile
  income : Income
  earnedIncludingTaxableScholarshipsCents : Int
  shortDueToAccountingChange443a1 : Bool
  sightAtCloseOrDeath : Sight
  spouseSightAtCloseOrDeath : Sight
  itemizedOnOriginalReturn : Bool
  spouseItemizedOnSeparateReturn : Bool
  requestedChange : Option Change
  deductions : Deductions
  deriving Repr, ToJson, FromJson

def spouseFiled (x : Return) := married x.persons && x.persons.spouse.any Spouse.filedOwnReturn
def changed (x : Return) := x.requestedChange.any (accepted (spouseFiled x))
def itemizes (x : Return) := x.itemizedOnOriginalReturn != changed x
def spouseUsesItems (x : Return) :=
  if changed x && spouseFiled x then itemizes x else x.spouseItemizedOnSeparateReturn

noncomputable def amended (x : Return) : Bool := by
  classical
  exact decide (∃ c, x.requestedChange = some c ∧ validChange (spouseFiled x) c)

noncomputable def chosen (x : Return) :=
  if amended x then !x.itemizedOnOriginalReturn else x.itemizedOnOriginalReturn

theorem changed_exact (x : Return) : changed x = amended x := by
  classical
  cases h : x.requestedChange <;> simp [amended,changed,h,← consent_exact]

theorem election_exact (x : Return) : itemizes x = chosen x := by
  simp only [itemizes,chosen,← changed_exact]
  cases changed x <;> cases x.itemizedOnOriginalReturn <;> decide

def useStandard (x : Return) :=
  let p := x.persons
  !itemizes x && !x.shortDueToAccountingChange443a1 &&
    (p.residence == .resident || p.residence == .indiaArticle21) &&
    !(married p && !joint p && spouseUsesItems x)

def permittedStandard (x : Return) : Prop :=
  x.shortDueToAccountingChange443a1 = false ∧ chosen x = false ∧
  (x.persons.residence = .indiaArticle21 ∨ x.persons.residence = .resident) ∧
  (married x.persons = true → x.persons.filing ≠ .mfj →
    ((amended x = true ∧ spouseFiled x = true) ∨ x.spouseItemizedOnSeparateReturn = false))

theorem allowed_exact (x : Return) : useStandard x = true ↔ permittedStandard x := by
  simp only [useStandard,permittedStandard,spouseUsesItems,election_exact,changed_exact,
    joint,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true]
  grind

def baseCents : Filing → Nat
  | .mfj | .qss => 3150000
  | .hoh => 2362500
  | _ => 1575000

def dependent (p : Profile) :=
  p.taxpayer.claimableByAnother || (joint p && p.spouse.any (fun s => s.adult.claimableByAnother))

def basic (x : Return) :=
  let base := baseCents x.persons.filing
  if dependent x.persons then min base (max 135000 (45000 + x.earnedIncludingTaxableScholarshipsCents).toNat)
  else base

def basicLimit (x : Return) : Nat :=
  let f := x.persons.filing
  let normal : Nat := if f = .mfj ∨ f = .qss then 2*1575000 else if f = .hoh then 2362500 else 1575000
  if dependent x.persons then
    if x.earnedIncludingTaxableScholarshipsCents ≤ 90000 then 135000
    else if x.earnedIncludingTaxableScholarshipsCents ≥ (normal : Int)-45000 then normal
    else x.earnedIncludingTaxableScholarshipsCents.toNat+45000
  else normal

theorem dependent_ceiling (x : Return) : basic x = basicLimit x := by
  simp only [basic,basicLimit]
  cases x.persons.filing <;> simp [baseCents] <;> split <;> (try split) <;> (try split) <;> omega

def additionUnits (a : Adult) (d : Date) (s : Sight) :=
  (if aged a d then 1 else 0) + (if Definitions.sight s then 1 else 0)

def qualifiesSight : Sight → Prop
  | .totallyBlind => True
  | .doesNotQualify => False
  | .measured v _ brief =>
    (v.denominator > 0 ∧ (v.widestFieldTenthsOfDegree ≤ 200 ∨
      200*v.betterEyeWithCorrectionNumerator ≤ 20*v.denominator)) ∨ brief = true

theorem vision_exact (s : Sight) : Definitions.sight s = true ↔ qualifiesSight s := by
  cases s <;> simp [Definitions.sight,Definitions.blind,qualifiesSight]
  grind

noncomputable def additionalClaims (a : Adult) (d : Date) (s : Sight) : Nat := by
  classical
  exact (if qualifiesSight s then 1 else 0) +
    (if a.birthday65.stamp ≤ (California.Statute.tomorrow d).stamp then 1 else 0)

theorem additional_exact (a : Adult) (d : Date) (s : Sight) :
    additionUnits a d s = additionalClaims a d s := by
  simp [additionUnits,aged,additionalClaims,← vision_exact,Nat.add_comm]

def spouseUnits (x : Return) :=
  let p := x.persons
  match p.spouse with
  | none => 0
  | some s =>
    if joint p || (married p && spouseClaim p s) then
      additionUnits s.adult (spouseClose p) x.spouseSightAtCloseOrDeath
    else 0

def standard (x : Return) :=
  let p := x.persons
  let per := if married p || p.filing == .qss then 160000 else 200000
  if useStandard x then basic x + (additionUnits p.taxpayer (close p) x.sightAtCloseOrDeath + spouseUnits x)*per
  else 0

noncomputable def standardDue (x : Return) : Nat := by
  classical
  let p := x.persons
  let first := additionalClaims p.taxpayer (close p) x.sightAtCloseOrDeath
  let second := match p.spouse with
    | none => 0
    | some s => if p.filing = Filing.mfj ∨ (married p = true ∧ spouse151 p s)
        then additionalClaims s.adult (spouseClose p) x.spouseSightAtCloseOrDeath else 0
  exact if permittedStandard x then basicLimit x +
    (if married p = false ∧ p.filing ≠ .qss then 200000 else 160000) * (second + first)
    else 0

theorem standard_exact (x : Return) : standard x = standardDue x := by
  classical
  simp only [standard,standardDue,spouseUnits,dependent_ceiling,← allowed_exact,additional_exact,
    ← spouse_claim_exact,joint,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  have eqRate : (if married x.persons = true ∨ x.persons.filing = .qss then 160000 else 200000) =
      (if married x.persons = false ∧ x.persons.filing ≠ .qss then 200000 else 160000) := by grind
  rw [eqRate]
  cases x.persons.spouse <;> simp [Nat.add_comm,Nat.mul_comm]

-- A statutory gross income test and a stricter line 12d checkbox
-- can differ on excluded income or an optional separate return.
def boxReview (x : Return) :=
  useStandard x && married x.persons && !joint x.persons && spouseUnits x > 0 &&
    (x.persons.filing != .mfs || x.persons.spouse.any (fun s => s.filedOwnReturn ||
      s.incomeAfterCommunityAllocation != .noIncome))

def documented (x : Return) :=
  profileOK x.persons && (!x.spouseItemizedOnSeparateReturn || x.persons.spouse.any Spouse.filedOwnReturn) &&
  (!useStandard x || (Definitions.sightDocumented x.sightAtCloseOrDeath &&
    (!x.persons.spouse.any (fun s => joint x.persons || (married x.persons && spouseClaim x.persons s)) ||
      Definitions.sightDocumented x.spouseSightAtCloseOrDeath)))

structure Assessment where
  electionChanged : Bool
  deductsItems : Bool
  standardCents : Nat
  itemsAuthorizedBeforeElectionCents : Nat
  seniorHundredths : Nat
  disasterCents : Nat
  signedTaxableHundredths : Int
  separateSpouseCheckboxReview : Bool
  deriving Repr, DecidableEq, ToJson

def assess (x : Return) : Assessment :=
  let d := x.deductions
  let a := (compute x.persons x.income).enhancedHundredthsOfCent
  let elected := if itemizes x then d.remainingItemizedCents else standard x
  let subs := d.section199ACents+d.tips224Cents+d.overtime225Cents+d.interest163h4Cents+d.qualifiedNetDisaster165h6BCents
  ⟨changed x,itemizes x,standard x,d.remainingItemizedCents,a,d.qualifiedNetDisaster165h6BCents,
    100*(agi x.income-elected-subs)-a,boxReview x⟩

noncomputable def assessmentDue (x : Return) : Assessment :=
  let d := x.deductions
  let a := (prescribed x.persons x.income).enhancedHundredthsOfCent
  let shared := d.qualifiedNetDisaster165h6BCents + d.interest163h4Cents + d.overtime225Cents +
    d.tips224Cents + d.section199ACents
  let taxable := if chosen x then
      100*x.income.grossCents - (100*(x.income.aboveLineCents + d.remainingItemizedCents + shared) + a : Nat)
    else 100*(x.income.grossCents - x.income.aboveLineCents - shared - standardDue x) - a
  ⟨amended x,chosen x,standardDue x,d.remainingItemizedCents,a,d.qualifiedNetDisaster165h6BCents,taxable,boxReview x⟩

theorem gross_and_adjusted (x : Return) : assess x = assessmentDue x := by
  simp only [assess,assessmentDue,agi,changed_exact,election_exact,standard_exact,compute_exact]
  cases chosen x <;> simp <;> omega

inductive Facts where
  | individual (filing : Return)
  | entity (grossCents : Int) (chapter1Cents : Nat)
  deriving Repr, ToJson, FromJson

inductive Result where
  | individual (value : Assessment)
  | entity (signedTaxableCents : Int)
  deriving Repr, DecidableEq, ToJson

def verify := "Reconcile the two returns, dates and physician evidence for a non-total blindness claim"

def run : Facts → Outcome Result
  | .individual x => if documented x then .ordinary (.individual (assess x)) else .needs verify
  | .entity g d => .special (.entity (g-d))

def law : Facts → Outcome Result → Prop
  | .individual x,y => documented x = true ∧ y = .ordinary (.individual (assessmentDue x)) ∨
      documented x = false ∧ y = .needs verify
  | .entity g d,y => ∃ n, n+(d : Int)=g ∧ y = .special (.entity n)

theorem agrees (x : Facts) (y : Outcome Result) : run x = y ↔ law x y := by
  cases x with
  | individual x => simp only [run,law,gross_and_adjusted]; grind
  | entity g d =>
    have q (n : Int) : n+(d : Int) = g ↔ n = g - d := by omega
    simp [run,law,q,eq_comm]

def disaster : Return :=
  ⟨couple,highIncome,12000000,false,.doesNotQualify,.measured ⟨20,199,200⟩ true false,
    false,false,none,⟨0,0,0,0,400000,4200000⟩⟩

def change : Change := ⟨true,false,false,true,true,true,true⟩

theorem disaster_deducted_once :
    (assess disaster).standardCents = 3630000 ∧
    (assess disaster).signedTaxableHundredths = 1527000000 ∧
    (assess {disaster with requestedChange := some change}).signedTaxableHundredths = 1470000000 ∧
    accepted true {change with assessmentPeriodAgreed := false} = false ∧
    accepted false {change with taxpayer7122 := true} = false ∧
    standard {disaster with shortDueToAccountingChange443a1 := true} = 0 := by decide +kernel

def taxable := rule law run agrees (.individual disaster)

end TaxLaw.CheckFederalStandard
