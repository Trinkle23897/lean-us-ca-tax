import TaxLaw.CorrectedRecord
namespace TaxLaw.Disputes
open SourceReading Procedure Merchants Lean
inductive FilingRoute where
  | domesticCourt | outsideCourt | caNPA | caNOA
  deriving Repr,DecidableEq,ToJson,FromJson
def duration : FilingRoute → Nat
  | .domesticCourt => 90
  | .outsideCourt => 150
  | .caNPA => 60
  | .caNOA => 30
abbrev days := California.Statute.plusDays
structure Letter where
  validDateMailed : Date
  deadlineSpecified : Option Date
  legallyFiledAt : Option Date
  holidays : List Date
  deriving Repr,ToJson,FromJson
structure Timing where
  route : FilingRoute
  ordinary : Date
  bySpecifiedOrLaw : Date
  timely : Option Bool
  deriving Repr,DecidableEq,ToJson
def outsideUS (v : Bool) := if v then FilingRoute.outsideCourt else .domesticCourt
def extend (byLaw : Date) (written : Option Date) := Remedy.laterDate byLaw (written.getD byLaw)
def inTime (f byLaw : Date) (shown : Option Date) := decide (f.stamp≤(extend byLaw shown).stamp)
theorem either_deadline (submitted statutory printed : Date) :
    inTime submitted statutory (some printed) = true ↔
      submitted.stamp≤statutory.stamp ∨ submitted.stamp≤printed.stamp := by
  unfold inTime extend Remedy.laterDate; simp only [Option.getD_some]; split <;> simp_all <;> omega
def period (r : FilingRoute) (n : Letter) : Except String Timing := do
  let d := n.validDateMailed
  if !d.valid || d.year<2000 || !(n.holidays.all (·.valid)) ||
      (n.deadlineSpecified.toList ++ n.legallyFiledAt.toList).any (fun t => !t.valid || t.stamp<d.stamp) then
    throw "Valid notice and effective filing dates required."
  let some byLaw := Returns.following (days (duration r) d) n.holidays
    | throw "No verified business day."
  let date := extend byLaw n.deadlineSpecified
  if !Secured.openDay n.holidays date then
    throw "The specified later deadline falls on a closure. Check the controlling deadline."
  return ⟨r,byLaw,date,n.legallyFiledAt.map (fun k => inTime k byLaw n.deadlineSpecified)⟩
def petitions : Article "US:6213" :=
  ⟨onFacts (fun q : Bool × Letter => period (outsideUS q.1) q.2)⟩
def initialProtest : Article "CA:19041" := ⟨onFacts (period .caNPA)⟩
def otaTime : Article "CA:19045" := ⟨onFacts (period .caNOA)⟩
def taxDifference (q : Sanctions.TaxFigures) :=
  q.required+q.rebate-(q.shown+q.previouslyAssessedOrCollectedNotShown)
theorem difference_same_basis (q : Sanctions.TaxFigures) :
    taxDifference q = Sanctions.underpaid q := by
  simp only [taxDifference,Sanctions.underpaid,Sanctions.understated]; omega
def deltaUS : Article "US:6211" := ⟨onFacts taxDifference⟩
def deltaCA : Article "CA:19043" := ⟨onFacts taxDifference⟩
def mailings (joint separateResidencesNotified : Bool) :=
  if joint && separateResidencesNotified then 2 else 1
def noticeUS : Article "US:6212" :=
  ⟨direct (fun q : Bool × Bool × Bool => q.1)
    (fun (_coveredDetermination,joint,notified) => mailings joint notified)⟩
def noticeSpouses : Article "CA:19035" := ⟨noticeUS.rule⟩
def explanation : Article "CA:19034" :=
  ⟨onFacts (fun otherwiseValidMissingDeadline : Bool =>
    ("Reasons, computation and final protest date required.",otherwiseValidMissingDeadline))⟩
def dateEvidence : Article "CA:19050" :=
  ⟨direct (fun mailingCertified : Bool => mailingCertified) (fun _ => "Prima facie evidence of deficiency assessment and giving notice.")⟩
end TaxLaw.Disputes
