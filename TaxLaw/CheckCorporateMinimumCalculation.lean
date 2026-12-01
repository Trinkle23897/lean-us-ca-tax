import TaxLaw.CheckCorporateMinimumAccount

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

namespace CorporateAMT

structure Return where
  subject : Account
  firstActivityIfUnregistered : Option California.Date
  ubtiCents : Option Int
  current : Option Detail
  previouslyUnassessedCessationPeriod : Option Detail
  deriving Repr, ToJson, FromJson

def appliesInYear (x : CaliforniaYear) (start : Option California.Date) : Bool :=
  let here := x.minimum.contact.year.contains
  start.any here || x.minimum.enrollments.any (fun r => r.firstBusiness.any here || r.ceasedBusiness.any here) ||
  x.lastCessation.any (fun d => here d.ceasedOn) || endingThisYear x || newlyActive x || sourceAfter x

def EventInYear (x : CaliforniaYear) (start : Option California.Date) :=
  let here := x.minimum.contact.year.contains
  (∃ t, start = some t ∧ here t) ∨
  (∃ r ∈ x.minimum.enrollments, ∃ t, (r.firstBusiness = some t ∨ r.ceasedBusiness = some t) ∧ here t) ∨
  (∃ s, x.lastCessation = some s ∧ here s.ceasedOn) ∨
  EndsThisYear x ∨ TradingAfterSourceOnly x ∨ SourceAfterTrading x

theorem during_period (x : CaliforniaYear) (start : Option California.Date) :
    appliesInYear x start ↔ EventInYear x start := by
  simp [appliesInYear, EventInYear, any_witness, List.any_eq_true, recorded_end, new_activity, later_receipts]
  grind

structure Direction where
  ifSubjectToArticle4ApplyArticles4To9Except23221 : Bool
  applyCommencementOrExitLawUsingChapterAMTIAndRate : List String
  deriving Repr, DecidableEq, ToJson

def commencementReferences :=
  ["18601","23151","23151.1","23151.2","23181","23183","23183.1","23183.2",
   "23201–23204","23222–23224.5","23282","23332.5","23504"]

def eventDirections (q : Return) : Direction :=
  match q.subject with
  | .income x | .franchise x =>
    ⟨true, if appliesInYear x q.firstActivityIfUnregistered then commencementReferences else []⟩
  | .unrelated _ => ⟨false,[]⟩

def Instructions (q : Return) (v : Direction) : Prop :=
  match q.subject with
  | .income x | .franchise x => v.ifSubjectToArticle4ApplyArticles4To9Except23221 ∧
    (EventInYear x q.firstActivityIfUnregistered →
      v.applyCommencementOrExitLawUsingChapterAMTIAndRate = commencementReferences) ∧
    (¬ EventInYear x q.firstActivityIfUnregistered → v.applyCommencementOrExitLawUsingChapterAMTIAndRate = [])
  | .unrelated _ => v = ⟨false,[]⟩

theorem startup_and_exit (q : Return) (v : Direction) : eventDirections q = v ↔ Instructions q v := by
  cases h : q.subject <;> cases v <;> simp [eventDirections,Instructions,h,←during_period] <;> grind

def forPeriod (q : Return) (r : Regular) :=
  if r.measuredPeriod == .alreadyEnded then q.previouslyUnassessedCessationPeriod else q.current

structure Liability where
  track : Track
  measure : Regular
  excludedInstallmentsMillionths : Nat
  alternative : IncomeAmounts
  minimum : Applicable
  applyToPeriods : Direction
  deriving Repr, DecidableEq, ToJson

def plausible (t : Track) (d : Detail) :=
  d.months443 > 0 && d.months443 ≤ 12 &&
    ((t == .unrelatedTrust) == (d.income.earningsType == .noncorporateTrust))

def compute (q : Return) (t : Track) : Option Liability := do
  let r ← regular q.subject q.ubtiCents
  let d ← forPeriod q r
  if !plausible t d then none else
  let i ← localIncome d.income
  let b ← financialNet t r d
  let a ← compareReadings t r d i b
  return ⟨t,r,d.additionalTax24667e1Millionths+d.additionalTax24667f2Millionths,i,a,eventDirections q⟩

def Assessment (q : Return) (t : Track) (v : Liability) :=
  v.track = t ∧ RegularCharge q.subject q.ubtiCents v.measure ∧ Instructions q v.applyToPeriods ∧
  ∃ d, (if v.measure.measuredPeriod = .alreadyEnded then q.previouslyUnassessedCessationPeriod else q.current) = some d ∧
    1 ≤ d.months443 ∧ d.months443 ≤ 12 ∧ (t = .unrelatedTrust ↔ d.income.earningsType = .noncorporateTrust) ∧
    v.excludedInstallmentsMillionths = d.additionalTax24667f2Millionths + d.additionalTax24667e1Millionths ∧
    LocalIncome d.income v.alternative ∧
    ∃ b, SurtaxBase t v.measure d b ∧ TaxComparison t v.measure d v.alternative b v.minimum

theorem pre_credit_comparison (q : Return) (t : Track) (v : Liability) :
    compute q t = some v ↔ Assessment q t v := by
  have h (d : Detail) : plausible t d ↔ 1 ≤ d.months443 ∧ d.months443 ≤ 12 ∧
      (t = .unrelatedTrust ↔ d.income.earningsType = .noncorporateTrust) := by
    by_cases k : t = Track.unrelatedTrust <;>
      by_cases f : d.income.earningsType = EarningsType.noncorporateTrust <;>
      simp [plausible,k,f] <;> grind
  cases v
  simp [compute,Assessment,Option.bind_eq_some_iff,forPeriod,←lawful_comparator,←startup_and_exit,
    ←same_allocation,←separate_rate_base,←preserve_both_readings,h,Nat.add_comm]
  grind

def gap := "核实涉税身份、所选年度的税基与分摊、短年度月数及金融业年化净额。免税信托须备齐 §23455 和 P(541) 两套数据"

def minimumTax (q : Return) : Outcome Liability :=
  match regime q.subject with
  | none => .needs gap
  | some .chapter4_5S | some .outside => .outside
  | some t =>
      match compute q t with
      | none => .needs gap
      | some v => if t == .unrelatedTrust then .special v else .ordinary v

def Imposed (q : Return) : Outcome Liability → Prop
  | .outside => Classified q.subject .outside ∨ Classified q.subject .chapter4_5S
  | .ordinary v => ∃ t, Classified q.subject t ∧ t ∉ [Track.outside,.chapter4_5S,.unrelatedTrust] ∧ Assessment q t v
  | .special v => Classified q.subject .unrelatedTrust ∧ Assessment q .unrelatedTrust v
  | .needs premise => premise = gap ∧
      ¬ ∃ t, Classified q.subject t ∧ (t = Track.outside ∨ t = Track.chapter4_5S ∨ ∃ v, Assessment q t v)

theorem tentative_less_regular (q : Return) (v : Outcome Liability) : minimumTax q = v ↔ Imposed q v := by
  cases t : regime q.subject with
  | none => cases v <;> simp [minimumTax, Imposed,←chapter_and_measure,t,eq_comm]
  | some kind =>
    cases c : compute q kind <;> cases kind <;> cases v <;>
      simp [minimumTax,Imposed,←chapter_and_measure,←pre_credit_comparison,t,c] <;> grind

def financialDetails : Detail :=
  ⟨12,⟨⟨1,1,40000000,0,40000000,0,0⟩,.general,10000000,0,0,0⟩,321,500,none,none⟩
def bankExample : Return := ⟨.franchise (activeCalifornia bank),none,none,some financialDetails,none⟩
def stateMinimum := rule Imposed minimumTax tentative_less_regular bankExample

theorem different_bases_for_bank :
    (compute bankExample .bank).map (·.minimum.tax) =
      some ⟨48000000,28600*48000000,10840*48000000,17760*48000000⟩ ∧
    minimumTax {bankExample with current := none} = .needs gap ∧
    minimumTax {bankExample with current := none, subject := .franchise (activeCalifornia {bank with sUnder23801 := true})} =
      .outside := by decide +kernel

def trustIllustration : Return :=
  let k : Income := ⟨⟨1,1,60000000,0,0,0,0⟩,.noncorporateTrust,10000000,0,0,0⟩
  let p := { financialDetails with income := k, trust := some ⟨onForm541,60000000,0⟩ }
  ⟨.unrelated Unrelated.exemptTrust,none,some 0,some p,none⟩

def trustTentatives (r : Return) : Option (Nat × Nat) :=
  match minimumTax r with
  | .special v => v.minimum.separate541ComparisonRequiringReconciliation.map
      fun c => (v.minimum.tax.tentativeUnits,c.tentativeUnits)
  | _ => none

theorem even_identical_bases_produce_different_tax :
    trustTentatives trustIllustration = some (39900*48000000,42000*48000000) := by decide +kernel

end CorporateAMT
end TaxLaw.CheckCorporate
