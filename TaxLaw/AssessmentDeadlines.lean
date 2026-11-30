import TaxLaw.PairedAssessmentLiabilities
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure ExtendedPeriod where
  agreed : Date
  inWritingByPayer : Bool
  beforeExpirationTimeOnLastDay : Bool
  throughDay : Date
  deriving Repr, ToJson, FromJson
def nextDeadline (old : Date) (e : ExtendedPeriod) :=
  if e.inWritingByPayer && old == e.agreed && e.beforeExpirationTimeOnLastDay && old.stamp < e.throughDay.stamp
  then e.throughDay else ExciseAssessment.extendBefore old e.agreed e.throughDay e.inWritingByPayer
def extendedThrough (day : Date) (original : Date) (agreements : List ExtendedPeriod) : Option Date := do
  guard (day.valid && original.valid && agreements.all fun e => e.agreed.valid && e.throughDay.valid)
  let previous := agreements.filter (fun e => e.agreed.stamp ≤ day.stamp)
  guard ((previous.zip (previous.drop 1)).all fun (a,b) => a.agreed.stamp ≤ b.agreed.stamp)
  return previous.foldl nextDeadline original
def deadlineFromLimit : AssessmentLimit → Option Date
  | .through d => some d | _ => none
structure NoticeLimitation where
  period : LimitationFacts
  notice : AssessmentDelivery
  agreements : List ExtendedPeriod
  deriving Repr, ToJson, FromJson
def assessmentRoute (basis : String) (period : LimitationFacts) : String :=
  match basis with
  | "30207" => "30206" | "32272" => "32271" | "38417" => "38416" | "40077" => "40076"
  | "41076" => "41075" | "45202" => "45201" | "46203" => "46202" | "50113.1" => "50113"
  | "55062" => "55061" | "60315" => "60311" | "7675" => "7671" | "8782" => "8781"
  | "43202" => if generatingOrHandlingFee period.hazardousChargeUnder period.statutoryDue then "43201.01" else "43201"
  | _ => "6486"
def lawAsServed (basis : String) (x : NoticeLimitation) :=
  if x.period.filed.any (fun d => x.notice.day.stamp < d.stamp) then AssessmentLimit.incomplete
  else applicableServiceLimit basis x.period x.notice.day
def earliestService (basis : String) (x : NoticeLimitation) :=
  (siteLiability basis (beforeAssessmentChange x.notice.day) x.period).bind relatedFinal
def allowedUntil (basis : String) (x : NoticeLimitation) : Option Date := do
  let endAt ← deadlineFromLimit (lawAsServed basis x)
  extendedThrough x.notice.day endAt x.agreements
def statuteWindow (basis : String) (x : NoticeLimitation) : Option Bool := do
  match lawAsServed basis x with
  | .misconduct | .reciprocal => return true
  | .incomplete | .qualifiedUse => none
  | .through _ =>
     let last ← allowedUntil basis x
     return (earliestService basis x).all (fun first => first.stamp ≤ x.notice.day.stamp) &&
       x.notice.day.stamp ≤ last.stamp
def statuteSatisfied (basis : String) (x : NoticeLimitation) :=
  statuteWindow basis x == some true &&
    (assessmentServiceDay (assessmentRoute basis x.period) x.notice).isSome
def serviceDeadlineRows (src basis : String) (x : NoticeLimitation) : Plan Effect :=
  let limit := lawAsServed basis x
  let normal := deadlineFromLimit limit
  let last := allowedUntil basis x
  let extended := last.isSome && normal != last
  let timed := statuteWindow basis x
  let satisfied := statuteSatisfied basis x
  let legacy := beforeAssessmentChange x.notice.day
  let alternative := siteLiability basis legacy x.period
  let applicable (useRule : Bool) := [
     clause (useRule && normal.isSome) False (Effect.deadline (normal.getD x.notice.day)),
     clause (useRule && extended) False (.deadline (last.getD x.notice.day)),
     clause (useRule && limit == .misconduct) False (.instruction "Misconduct exception to the ordinary statutory service period."),
     clause (useRule && satisfied) False (.instruction "Meets the applicable notice method and period."),
     clause (useRule && timed == some false) False (.instruction "Outside this statutory notice window."),
     clause (useRule && (!satisfied && timed != some false)) False
        (.review "Check dated filing, authorized service, chronological extension agreements and any special period.") ]
  let sales := limit != .reciprocal && limit != .qualifiedUse
  let hazard := applicable alternative.isNone ++
    [clause legacy False (.instruction "Apply the pre-SB 166 rules, including disposal fees under HSC §25205.25(b) or (c).")]
  ⟨src,if src != basis then [
          [clause extended False (.instruction "A timely written agreement extended the period. Successive timely agreements may extend it further.")] ++ applicable normal.isSome]
        else if src == "6487" then [
          applicable (sales && !x.period.annual) ++
           [clause (limit == .qualifiedUse) False (.review "Apply the special §6452.1 return limitation.")],
          applicable (sales && x.period.annual),
          directRow (limit == .reciprocal) "Ordinary limitation inapplicable after complementary sales or use tax notice on the same property."]
        else if src == "43202" then [
          hazard,applicable (alternative.any (fun p => p.other == .hsc25205x2)),
          applicable (alternative.any (fun p => p.proposed == .hsc25205x2))]
        else [applicable true]⟩
def extensionCase : NoticeLimitation :=
  ⟨ordinaryLimitFacts,{assessmentExample .electricityConsumer with day := ⟨2025,5,23⟩},
   [⟨⟨2025,4,29⟩,true,false,⟨2025,5,15⟩⟩,⟨⟨2025,5,14⟩,true,false,⟨2025,5,25⟩⟩]⟩
theorem no_gap_between_agreements :
    statuteSatisfied "40077" extensionCase ∧
    allowedUntil "40077" extensionCase = some ⟨2025,5,25⟩ ∧
    allowedUntil "30207" extensionCase = some ⟨2025,4,25⟩ ∧
    !statuteSatisfied "40077" {extensionCase with agreements := [⟨⟨2025,5,1⟩,true,false,⟨2025,6,1⟩⟩]} :=
  by decide +kernel
theorem extension_never_shortens (d : Date) (e : ExtendedPeriod) :
    d.stamp ≤ (nextDeadline d e).stamp := by
  unfold nextDeadline ExciseAssessment.extendBefore
  split <;> grind
end TaxLaw.StateProcedureLaw
