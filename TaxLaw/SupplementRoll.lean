import TaxLaw.SupplementExempt

namespace TaxLaw.Supp
open SourceReading Lean California

/-- The assessment year in §75.11(d) is January–December even for
    events on the older fiscal roll. July 1 inclusive by default. -/
structure Limits where
  penalty503 : Bool
  penalty504 : Bool
  unrecordedAnd480or480_3Late : Bool
  communityLandTrust214_18Recapture : Bool
  writtenExtensions : List (Date × Date)
  deriving Repr, ToJson, FromJson

def deadline (event : Date) (r : Limits) : Option Date :=
  if r.penalty503 then none else
  let years := if r.penalty504 || r.unrecordedAnd480or480_3Late then 8 else 4
  let normal := if r.communityLandTrust214_18Recapture then Date.mk (event.year+6) 1 1
                else Date.mk (event.year+years) 7 1
  some (r.writtenExtensions.foldl (fun last (signed,through) =>
    if event.stamp ≤ signed.stamp && signed.stamp ≤ last.stamp && through.stamp > last.stamp
    then through else last) normal)

inductive Cause where
  | entire (base : Nat) | portionTransferred (transferredBase : Nat)
  | construction (totalAddedLessRemoved : Int)
  deriving Repr, ToJson, FromJson

structure OnRoll where
  whole : Nat
  remainder : Nat
  priorNetEntries : Int
  additionalExemptCents : Nat
  deriving Repr, ToJson, FromJson

def mostRecent (t : Cause) (r : OnRoll) : Int :=
  match t with
  | .entire value => value
  | .portionTransferred value => value + r.remainder
  | .construction cumulative => r.whole + cumulative

def netChange (t : Cause) (r : OnRoll) := mostRecent t r - r.whole - r.priorNetEntries

theorem no_reassessment_twice (x : OnRoll) (c : Cause) :
    (x.whole:Int) + x.priorNetEntries + netChange c x = mostRecent c x := by unfold netChange; omega

structure Enrollment where
  subject : Subject
  event : Date
  entered : Date
  limit : Limits
  cause : Cause
  current : Option OnRoll
  next : Option OnRoll
  currentRatePPM : Nat
  selectedKnownNextRatePPM : Option Nat
  deriving Repr, ToJson, FromJson

structure Portion where
  fiscalStart : Nat
  ratioPercent : Nat
  percentInPPM : Nat
  assessmentDollars : Int
  exemptValueCents : Nat
  taxChangeCents : Int
  cancellationDiscretion : Bool
  deriving Repr, ToJson, DecidableEq

/-- New lower roll values are signed. Do not take a second exemption
    on a negative assessment. Round once after the statutory factor. -/
def portion (yr ratePPM factor : Nat) (t : Cause) (roll : Option OnRoll) :
    Except String (Option Portion) := do
  if factor == 0 then
    if roll.isSome then throw "Do not supply a roll for this month"
    return none
  let some r := roll | throw "Supply each affected roll independently"
  if (r.whole:Int)+r.priorNetEntries < 0 || mostRecent t r < 0 ||
      r.remainder > r.whole then throw "Check the full, unaffected and previously enrolled amounts"
  let net := netChange t r
  let free := min (100*net.toNat) r.additionalExemptCents
  let excess := 100*net - (free:Int)
  let amount := (excess.natAbs*factor*ratePPM+50000000)/100000000
  let tax := if excess < 0 then -(amount:Int) else (amount:Int)
  return some ⟨yr,factor,ratePPM,net,free,tax,0 < tax && tax ≤ 2000⟩

structure Additions where
  deadlineInclusive : Option Date
  authorized : Bool
  inTime : Bool
  current : Option Portion
  next : Option Portion
  netTaxChangeCents : Int
  deriving Repr, ToJson, DecidableEq

def enroll (x : Enrollment) : Except String Additions := do
  let some (first,second) := Property.supplemental x.event | throw "Select an event in 2025"
  if !x.entered.valid || x.entered.stamp < x.event.stamp ||
     !x.limit.writtenExtensions.all (fun (a,b) => a.valid && b.valid && a.stamp ≤ x.entered.stamp) then
    throw "Check enrollment and effective written extension dates"
  let last := deadline x.event x.limit
  let timely := !last.any (fun j => j.stamp < x.entered.stamp)
  if !timely || !place x.subject then return ⟨last,place x.subject,timely,none,none,0⟩
  let curr ← portion (fiscal x.event) x.currentRatePPM first x.cause x.current
  let next ← portion (fiscal x.event+1) (x.selectedKnownNextRatePPM.getD x.currentRatePPM)
                second x.cause x.next
  return ⟨last,true,true,curr,next,
          (curr.map Portion.taxChangeCents).getD 0 + (next.map Portion.taxChangeCents).getD 0⟩

def countAndValid : Article "CA:75.11" :=
  ⟨direct (fun x => (enroll x).toOption.isSome) (fun x => (enroll x).toOption)⟩
def prorate : Article "CA:75.41" :=
  ⟨direct (fun x => (enroll x).toOption.isSome) (fun x => (enroll x).toOption)⟩

def house (june : Bool) : Enrollment :=
  ⟨⟨true,.real,true,true⟩,if june then ⟨2025,6,1⟩ else ⟨2025,5,31⟩,⟨2025,9,1⟩,
    ⟨false,false,false,false,[]⟩,.portionTransferred 350000,
    if june then none else some ⟨500000,250000,0,0⟩,some ⟨510000,255000,0,0⟩,10000,none⟩

theorem month_boundary :
    (enroll (house false)).toOption.map Additions.netTaxChangeCents = some 103000 ∧
    (enroll (house true)).toOption.map Additions.netTaxChangeCents = some 95000 := by decide +kernel
theorem last_to_enroll :
    (enroll {house true with entered := ⟨2029,7,1⟩}).toOption.map Additions.inTime = some true ∧
    (enroll {house true with entered := ⟨2029,7,2⟩}).toOption.map Additions.inTime = some false := by decide +kernel
theorem unlimited (e : Date) (c : Limits) (fraud : c.penalty503 = true) :
    deadline e c = none := by simp [deadline,fraud]

end TaxLaw.Supp
