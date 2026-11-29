import TaxLaw.FederalFilingPeriod
namespace TaxLaw.LiteralLaw
open Lean
open California (Date)
open Procedure (months)
structure ThirdParty where
  levyOrAgreement : Date
  onDate : Date
  requestForReturn6343b : Option Date
  adequateRequest : Bool
  relatedRegisteredOrCertifiedMail : Option Date
  deriving Repr,ToJson,FromJson
def initialPeriod (x : ThirdParty) := months x.levyOrAgreement 24
def levyChronology (x : ThirdParty) :=
  x.levyOrAgreement.valid && x.levyOrAgreement.stamp > 20170322 && x.onDate.valid &&
  x.levyOrAgreement.stamp ≤ x.onDate.stamp &&
  x.requestForReturn6343b.all (fun d =>
    d.valid && x.levyOrAgreement.stamp ≤ d.stamp && d.stamp ≤ x.onDate.stamp) &&
  x.relatedRegisteredOrCertifiedMail.all (fun n =>
     n.valid && n.stamp ≤ x.onDate.stamp && x.requestForReturn6343b.any (·.stamp ≤ n.stamp))
def filingToExtend (x : ThirdParty) :=
  x.requestForReturn6343b.filter fun d => x.adequateRequest && d.stamp ≤ (initialPeriod x).stamp
def earlierLimit (x : ThirdParty) (request : Date) :=
  let anniversary := months request 12
  match x.relatedRegisteredOrCertifiedMail with
  | none => anniversary
  | some n =>
    let after := months n 6
    if after.stamp < anniversary.stamp then after else anniversary
def timeThrough (x : ThirdParty) :=
  match filingToExtend x with
  | none => initialPeriod x
  | some a => Remedy.laterDate (initialPeriod x) (earlierLimit x a)
def ThirdPartyLimit (x : ThirdParty) : Nat :=
  match filingToExtend x with
  | none => (initialPeriod x).stamp
  | some d =>
    let last := (months d 12).stamp
    max (initialPeriod x).stamp
      (min last ((x.relatedRegisteredOrCertifiedMail.map (fun day => (months day 6).stamp)).getD last))

theorem request_duration (x : ThirdParty) :
    (timeThrough x).stamp = ThirdPartyLimit x := by
  unfold timeThrough ThirdPartyLimit
  cases filingToExtend x
  · rfl
  · simp [earlierLimit,Remedy.laterDate]
    cases x.relatedRegisteredOrCertifiedMail <;> simp <;> grind
theorem extension_never_shortens (x : ThirdParty) :
    (initialPeriod x).stamp ≤ (timeThrough x).stamp := by
  rw [request_duration];unfold ThirdPartyLimit;split
  · exact Nat.le_refl _
  · exact Nat.le_max_left ..
theorem no_revival (x : ThirdParty) (d : Date) (filed : x.requestForReturn6343b = some d)
    (late : (initialPeriod x).stamp < d.stamp) :
    timeThrough x = initialPeriod x := by
  simp [timeThrough,filingToExtend,filed,Nat.not_le.mpr late,Option.filter]

structure LimitCheck where
  throughDay : Date
  timely : Bool
  deriving DecidableEq,Repr,ToJson
def levyWindow (x : ThirdParty) : Option LimitCheck :=
  if levyChronology x then some ⟨timeThrough x,x.onDate.stamp ≤ (timeThrough x).stamp⟩ else none
def TimelyLevy (x : ThirdParty) (y : LimitCheck) :=
  levyChronology x ∧ y.throughDay = timeThrough x ∧ (y.timely ↔ x.onDate.stamp ≤ ThirdPartyLimit x)
theorem levy_window (x : ThirdParty) (y : LimitCheck) :
    levyWindow x = some y ↔ TimelyLevy x y := by
  unfold TimelyLevy;rw [←request_duration];cases y;unfold levyWindow;split <;> grind
end TaxLaw.LiteralLaw
