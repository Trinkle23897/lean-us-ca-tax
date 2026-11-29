import TaxLaw.SupplementRoll
import TaxLaw.Redetermination

namespace TaxLaw.Supp
open Lean California SourceReading
open Procedure (monthEndAfter)
open California.Statute (plusDays)

structure Mailing where
  printed : Date
  postmark : Option Date
  deriving Repr, ToJson, FromJson

def pivot (m : Mailing) :=
  let d := m.postmark.getD m.printed
  if d.stamp > m.printed.stamp then d else m.printed

structure Notices where
  assessmentNotice : Mailing
  assesseeNotified : Option Date
  bill : Mailing
  county1605cOrLA : Bool
  receivedAtLeast15DaysBefore1603Deadline : Bool
  swornLateReceiptAffidavit : Bool
  stipulatedValueErrorFiled1607 : Bool
  deriving Repr, ToJson, FromJson

def appeals (x : Notices) :=
  let ordinary := if x.county1605cOrLA then x.bill else x.assessmentNotice
  let late := !x.county1605cOrLA && !x.receivedAtLeast15DaysBefore1603Deadline && x.swornLateReceiptAffidavit
  (plusDays 60 (pivot ordinary),
    if late then some (plusDays 60 (pivot x.bill)) else none,
    if x.stipulatedValueErrorFiled1607 then x.assesseeNotified.map (monthEndAfter · 12) else none)

def required (months : Nat) : List String :=
  ["new base","current valuation","event date","supplement(s)","roll exemptions","mailing date",
    "XIII A","BOE items","claim within 30 days","informal review and appeal","80 and 1603",
    "51 and 1602","negative refund","approved form"] ++ (if months ≤ 5 then ["next valuation"] else [])

def notice : Article "CA:75.31" :=
  ⟨direct (fun x : Date × Bool × Notices => x.1.valid)
    (fun x => (required x.1.month,appeals x.2.2,
     if x.2.1 then "May accept written request for email" else "US mail to latest known address"))⟩
def survives : Article "CA:75.32" :=
  ⟨direct (fun receivedAndValid : Bool × Bool => !receivedAndValid.1) Prod.snd⟩

def assessmentData := ["name/address if known","parcel or description","rate area",
    "new land and improvement values separately","affected roll values","exemption","net supplement","event date"]
def transmit : Article "CA:75.40" :=
  ⟨direct (fun periodClosedProcessed : Bool × Bool => periodClosedProcessed.1 && periodClosedProcessed.2)
    (fun _ => ("Assessor shall send to auditor",assessmentData))⟩
def register : Article "CA:75.42" :=
  ⟨direct (fun x : Bool × Int => x.1) (fun x => (assessmentData,x.2))⟩

structure Overpaid where
  negativeEnrolled : Date
  sent : Date
  requestedPaidDueCents : Nat × Nat × Nat
  section5096 : Bool
  interest5151CentsDay30ThroughMail : Nat

def repay (x : Overpaid) :=
  let due := plusDays 90 x.negativeEnrolled
  let (claimed,paid,owing) := x.requestedPaidDueCents
  let refund := Realty.refund claimed paid owing
  (due,refund, if refund > 0 && x.section5096 && x.sent.stamp > due.stamp &&
     x.interest5151CentsDay30ThroughMail ≥ 1000 then x.interest5151CentsDay30ThroughMail else 0)
def excessRefund : Article "CA:75.43" :=
  ⟨direct (fun x => x.negativeEnrolled.stamp ≤ x.sent.stamp) repay⟩

def toCollector : Article "CA:75.50" :=
  ⟨direct (fun x : Bool × Nat => x.1) (fun x => ("Send to and charge collector",x.2))⟩
def issue : Article "CA:75.51" :=
  ⟨direct (fun _ : Bool => true) (fun county1605c =>
    assessmentData ++ ["total due","date","delinquency and penalties","Article XIII A",
      "taxes or rates by district/agency","informal review","clerk address",
      if county1605c then "appeal within 60 days of mailing or electronic transmittal"
        else "right and period for next year's reduction application"])⟩

/-- 5pm, before weekend, holiday and county closure adjustments. -/
def installments (mailed : Date) : Date × Date :=
  if mailed.month ≥ 7 && mailed.month ≤ 10 then
    (⟨mailed.year,12,10⟩,⟨mailed.year+1,4,10⟩)
  else (monthEndAfter mailed 1,monthEndAfter mailed 5)

structure Calendar where
  standardAppeal : Date
  receiptAppeal : Option Date
  stipulationAppeal : Option Date
  fullClaim : Date
  firstNominal : Date
  secondNominal : Date
  deriving Repr, ToJson, DecidableEq

def calendar (x : Notices) : Except String Calendar := do
  let valid (d : Mailing) := d.printed.valid && (d.postmark.getD d.printed).valid
  if !valid x.assessmentNotice || !valid x.bill || !x.bill.printed.valid2025 ||
      !x.assesseeNotified.toList.all Date.valid || x.assessmentNotice.printed.stamp > x.bill.printed.stamp then
    throw "Verify assessment notice, postmark and 2025 bill dates"
  let (usual,late,stip) := appeals x
  let (first,second) := installments x.bill.printed
  return ⟨usual,late,stip,plusDays 30 x.assessmentNotice.printed,first,second⟩

def fall (november : Bool) : Notices :=
  ⟨⟨⟨2025,9,16⟩,some ⟨2025,9,18⟩⟩,some ⟨2025,10,31⟩,
    ⟨if november then ⟨2025,11,1⟩ else ⟨2025,10,31⟩,none⟩,false,false,true,true⟩

theorem mailing_month :
    installments ⟨2025,10,31⟩ = (⟨2025,12,10⟩,⟨2026,4,10⟩) ∧
    installments ⟨2025,11,1⟩ = (⟨2025,12,31⟩,⟨2026,4,30⟩) := by decide +kernel

end TaxLaw.Supp
