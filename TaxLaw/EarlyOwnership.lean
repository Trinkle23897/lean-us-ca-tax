import TaxLaw.OwnerStatements
namespace TaxLaw.ReturnsData
open SourceReading Procedure Merchants Lean
structure ReturnSet where
  earliestActual : Date
  furnished : Date
  validMonthsExtended : Nat
  nonWeekendsClosed : List Date
  deriving Repr,ToJson,FromJson
structure Pair where
  form : Business
  us : ReturnSet
  ca : ReturnSet
  calendar2025FullYearOwnerAtSomeTimeNormalRulesChecked : Bool
  deriving Repr,ToJson,FromJson
structure KTime where
  returnBy : Date
  copyBy : Date
  returnOnTime : Bool
  copyOnTime : Bool
  deriving Repr,DecidableEq,ToJson
def checkSide (f : Business) (q : ReturnSet) (limit : Nat) : Except String KTime := do
  if !q.earliestActual.valid || !q.furnished.valid || q.earliestActual.year < 2026 || q.furnished.year < 2026 ||
      q.validMonthsExtended > limit || !(q.nonWeekendsClosed.all (·.valid)) then
    throw "Check original filing and delivery dates, extension and calendar."
  let some last := Returns.following (after ⟨2025,12,31⟩ (3+q.validMonthsExtended)) q.nonWeekendsClosed
    | throw "No return date."
  let some notice := (memberBy f q.earliestActual last).bind (Returns.following · q.nonWeekendsClosed)
    | throw "No statement date."
  return ⟨last, notice, q.earliestActual.stamp≤last.stamp,q.furnished.stamp≤notice.stamp⟩
structure Deadlines where
  us : KTime
  ca : KTime
  deriving Repr,DecidableEq,ToJson
def ownerCopies (q : Pair) : Except String Deadlines := do
  if !q.calendar2025FullYearOwnerAtSomeTimeNormalRulesChecked ||
       !(partners q.form || q.form==.subS) then
    throw "One US domestic and California partnership or S corporation. No disaster postponements or special rules."
  return ⟨← checkSide q.form q.us 6,← checkSide q.form q.ca (if q.form==.subS then 6 else 7)⟩
def partnerDates (s earlyUS earlyCA : Bool) : Pair :=
  let r (early : Bool) : ReturnSet := ⟨⟨2026,3,if early then 5 else 16⟩,⟨2026,3,10⟩,0,[]⟩
  ⟨if s then .subS else .general,r earlyUS,r earlyCA,true⟩
theorem earlier_owner :
    (ownerCopies (partnerDates false true true)).toOption.map (·.us.copyOnTime) = some true ∧
    (ownerCopies (partnerDates true true false)).toOption.map (fun x => (x.us.copyOnTime,x.ca.copyOnTime)) =
      some (false,true) := by decide +kernel
end TaxLaw.ReturnsData
