import California.Interpretation
import TaxLaw.SourceReading
import TaxLaw.Incorporation

namespace TaxLaw.Conform
open SourceReading Lean
open California (Date)

/-! Shared rules of RTC §§17024.5 and 23051.5. A dated
    amendment is tested only after the substantive reference
    and EVERY possible specific modification have been reviewed.
    Enactment, operative period, and state adoption differ. -/
inductive Reference where
  | ordinary | electingSmallBusiness (part11ch4_5 : Bool) | disc | fsc | personalHolding
  | foreignPersonalHolding | foreignTrust | foreignTaxesOrCredit | earned911
  | foreignCorporation (section367 : Bool) | federalCreditOrCarry | nonresidentAlien
  | personalExemption151 | generationSkipping2601 | estate2001or2101
  deriving DecidableEq, Repr, ToJson, FromJson

def omitted (company : Bool) : Reference → Bool
  | .ordinary => false
  | .electingSmallBusiness allowance => !company && !allowance
  | .disc | .personalHolding | .foreignPersonalHolding | .foreignTrust | .foreignTaxesOrCredit |
    .federalCreditOrCarry => true
  | .fsc => company
  | .foreignCorporation use367 => !company && !use367
  | _ => !company

inductive Treatment where
  | unsettled | ordinary | enactedThrough (last : Date)
  | speciallyAdopted | speciallyDisallowed
  deriving Repr, FromJson, ToJson, DecidableEq

inductive Kind where
  | codified | relatedUncodified | sunset107_16 | corrective101_508 | debt98_369or99_121
  deriving DecidableEq, Repr, FromJson, ToJson

structure Test where
  yearBegins : Date
  federalEnactment : Date
  incorporatesProvision : Option Bool
  applicableToEventAndPeriod : Option Bool
  kind : Kind
  reference : Reference
  /-- Specific adoption or date must be established independently. -/
  specific : Treatment
  deriving Repr, FromJson, ToJson

def specified (t : Test) :=
  match t.specific with
  | .enactedThrough last => if last.valid then some last else none
  | _ => California.Construction.specifiedDate t.yearBegins.year

inductive Result where
  | checkVersion | notIncorporated | wrongPeriod | specialBar | omittedReference
  | tooRecent | specialDateRequired | appliesSubjectToModifications
  deriving DecidableEq, Repr, ToJson

/-- This is a test on one federal enactment and one event.
    A failure does not itself resolve an earlier federal version. -/
def prelim (t : Test) : Option Result :=
  if !t.yearBegins.valid || !t.federalEnactment.valid || t.incorporatesProvision.isNone ||
     t.applicableToEventAndPeriod.isNone || t.specific == .unsettled then some .checkVersion
  else if t.specific == .speciallyDisallowed then some .specialBar
  else if t.incorporatesProvision == some false then some .notIncorporated
  else if t.applicableToEventAndPeriod == some false then some .wrongPeriod
  else none

def byDate (company : Bool) (t : Test) (date : Date) : Result :=
  if omitted company t.reference then .omittedReference
  else match t.kind with
    | .debt98_369or99_121 => if t.yearBegins.year < 1987 then .wrongPeriod else .appliesSubjectToModifications
    | .corrective101_508 | .sunset107_16 => .appliesSubjectToModifications
    | .codified | .relatedUncodified =>
      if t.kind == .relatedUncodified && t.federalEnactment.year < 1987 then .specialDateRequired
      else if t.federalEnactment.stamp > date.stamp then .tooRecent else .appliesSubjectToModifications

def defaultResult (company : Bool) (t : Test) :=
  ((specified t).map (byDate company t)).getD .checkVersion

def readVersion (company : Bool) (t : Test) : Result :=
  (prelim t).getD (if t.specific == .speciallyAdopted then .appliesSubjectToModifications else defaultResult company t)

def rule (company : Bool) :=
  checked (fun _ => true) (fun t => t.specific == .speciallyAdopted)
    (fun t => (prelim t).getD (defaultResult company t))
    (fun t => (prelim t).getD .appliesSubjectToModifications)
    (readVersion company) (by intros; unfold readVersion; split <;> rfl)

def personal : Article "CA:17024.5" := ⟨rule false⟩
def corporate : Article "CA:23051.5" := ⟨rule true⟩

theorem reference_required (t : Test) (c : Bool)
    (used : readVersion c t = .appliesSubjectToModifications) :
    t.incorporatesProvision = some true ∧ t.applicableToEventAndPeriod = some true ∧
       t.specific ≠ .unsettled ∧ t.specific ≠ .speciallyDisallowed := by
  have conditions : t.incorporatesProvision ≠ none ∧ t.incorporatesProvision ≠ some false ∧
      t.applicableToEventAndPeriod ≠ none ∧ t.applicableToEventAndPeriod ≠ some false ∧
      t.specific ≠ .unsettled ∧ t.specific ≠ .speciallyDisallowed := by
    simp [readVersion,prelim] at used
    grind
  have yes : ∀ s : Option Bool, s ≠ none → s ≠ some false → s = some true := by
    intro s ne nf
    cases s with
    | none => contradiction
    | some b => cases b <;> simp_all
  obtain ⟨a,b,d,e,k,n⟩ := conditions
  exact ⟨yes _ a b,yes _ d e,k,n⟩

theorem version_agrees (year : Nat) (window : 2015 ≤ year ∧ year ≤ 2025) :
    (California.Construction.specifiedDate year).map Date.stamp =
      Incorporation.specified year false := by
  have a : ¬year < 1983 := by omega
  have b : year ≠ 1983 := by omega
  by_cases c : year < 2025
  · simp [Incorporation.specified,California.Construction.specifiedDate,Date.stamp,window,a,b,c,Nat.not_le.mpr c]
  · have e : year = 2025 := by omega
    subst year
    decide +kernel

theorem new_enactment (c : Bool) (t : Test) (date : Date)
   (enactedLater : date.stamp < t.federalEnactment.stamp)
   (normal : t.kind = .codified) (limit : specified t = some date)
   (adopted : readVersion c t = .appliesSubjectToModifications) :
   t.specific = .speciallyAdopted := by
  simp [readVersion,prelim,defaultResult,byDate,limit,normal,enactedLater] at adopted
  grind

def regulation (finalOrTemporary contradictsStateActOrFTB : Bool) :=
  finalOrTemporary && !contradictsStateActOrFTB

def limitationPeriod (ircLimitationsPeriod : Bool) (years : Nat) :=
  if ircLimitationsPeriod && years == 3 then 4 else years

def agi (forLimitation currentOrFormerRDP : Bool) (state17072 federal : Int)
    (asSpousesAndStateStatus : Option Int) :=
  if !forLimitation then some state17072 else if currentOrFormerRDP then asSpousesAndStateStatus else some federal

theorem agi_columns (personal federal : Int) (rdp : Bool) :
    agi false rdp personal federal none = some personal ∧
    agi true false personal federal none = some federal ∧
    agi true true personal federal none = none := by simp [agi]

def companyTI (chapter2_2point5or3 unrelatedArticle2Ch4 : Bool) (net unrelated23732 : Int) :=
  if chapter2_2point5or3 then some net else if unrelatedArticle2Ch4 then some unrelated23732 else none

structure Both where
  cutoff : Option Date
  pit : Result
  corporation : Result
  deriving Repr, DecidableEq, ToJson

def compare (x : Test) : Both := ⟨specified x,readVersion false x,readVersion true x⟩

def july (adoptedBySpecificStateLaw : Bool) : Test :=
  ⟨⟨2025,1,1⟩,⟨2025,7,4⟩,some true,some true,.codified,.ordinary,
    if adoptedBySpecificStateLaw then .speciallyAdopted else .ordinary⟩

end TaxLaw.Conform
