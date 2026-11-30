import TaxLaw.UniformLocalBilling
import TaxLaw.CountyRights

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open California (Date)
open Local

structure RebateTerms where
  partiesAllNamed : Bool
  receiptsThroughJune : List Nat
  precedingFiscalYear : List Nat
  originalAndRevisedDates : List Date
  partyPercentages : List Nat
  otherPercentages : List Nat
  deriving Repr, ToJson, FromJson

inductive RequestResponse where
  | noRequest | undecided | granted | denied (certifiedMail : Date)
  deriving Repr, ToJson, FromJson

structure RebateNotice where
  reportYear : Nat
  provisions : AnnualRebates
  submitted : Option Date
  published : Option Date
  visibleLink : Bool
  onSubsidyPage : Bool
  agreements : List RebateTerms
  noticeAddressedAndDeposited : Bool
  request : RequestResponse
  closed : List Date
  daysInDefaultThrough : Date
  optionalAssessedDollars : Nat
  adjustmentsAndCosts : Nat
  deriving Repr, ToJson, FromJson

namespace RebateNotice
def active (x : RebateNotice) := x.provisions.agency53084_5 && x.reportYear≥2025
def due (x : RebateNotice) : Date := ⟨x.reportYear,4,30⟩
def positive (x : RebateNotice) := x.provisions.oneOrMoreAgreementsResultedInPriorFiscalYearRebate
def timely (x : RebateNotice) (d : Option Date) :=
  d.any fun when=>when.valid && when.year==x.reportYear && when.stamp≤x.due.stamp
def late (x : RebateNotice) :=
  !x.timely x.submitted || (x.positive && (!x.timely x.published || !x.visibleLink))
def mailed (x : RebateNotice) := x.provisions.certifiedMailOfDepartmentFailureNotice.filter fun d=>
  x.noticeAddressedAndDeposited && d.valid && x.due.stamp<d.stamp
def basic (x : RebateNotice) := x.mailed.map (California.Statute.plusDays 45)
def expires (x : RebateNotice) : Option Date := do
  let first ← x.mailed
  let normal := California.Statute.plusDays 45 first
  match x.request with
  | .noRequest => return normal
  | .undecided => none
  | .granted =>
    guard (mayExtend x.provisions)
    let starts ← Returns.following (California.Statute.plusDays 1 normal) x.closed
    return California.Statute.plusDays 29 starts
  | .denied d =>
    guard (d.valid && first.stamp≤d.stamp)
    return California.Statute.plusDays 10 d
def days (x : RebateNotice) : Option Nat := do
  if !x.active || !x.late || x.provisions.certifiedMailOfDepartmentFailureNotice.isNone then return 0
  guard x.daysInDefaultThrough.valid
  let d ← x.expires
  return civilDay x.daysInDefaultThrough - civilDay d
def ceiling (x : RebateNotice) := x.days.map lateCeiling
def lines (x : RebateNotice) : List EstimateLine :=
  let a := x.active
  let report := a && x.positive
  let notice := a && x.late && x.mailed.isSome
  let n := x.days.getD 0
  let date := fun (q : Bool) (d : Option Date)=>quarterDate (q && d.isSome) (d.getD x.due)
  let grant := match x.request with | .granted=>true | _=>false
  let denial := match x.request with | .denied _=>true | _=>false
  let amounts := fun (f : RebateTerms → List Nat)=>baseLine report ((x.agreements.flatMap f).sum)
  let complete := fun (f : RebateTerms → Bool)=>metTest (report && !x.agreements.isEmpty && x.agreements.all f)
  let fund := x.ceiling.bind fun v=>
    if x.optionalAssessedDollars≤v then some (x.optionalAssessedDollars-x.adjustmentsAndCosts) else none
  [metTest a,metTest x.provisions.agency53084_5,metTest x.positive,
   quarterDate report x.due ++ metTest (report && x.timely x.published),metTest (report && x.visibleLink),
   metTest (report && x.onSubsidyPage),quarterDate (a && !x.positive) x.due ++ taxLine (a && !x.positive) "Zero report only. Posting excused.",
   quarterDate report x.due ++ numbers report x.agreements.length,complete (·.partiesAllNamed),
   amounts (·.receiptsThroughJune),amounts (·.precedingFiscalYear),
   complete (fun p=>!p.originalAndRevisedDates.isEmpty && p.originalAndRevisedDates.all (·.valid)),
   numbers report (x.agreements.flatMap (·.partyPercentages)).length,
   numbers report (x.agreements.flatMap (·.otherPercentages)).length,date notice x.basic,
   metTest (notice && mayExtend x.provisions),date (notice && grant) x.expires,date (notice && denial) x.expires,
   date notice x.mailed,knownDollars x.ceiling,baseLine x.days.isSome (1000*min 180 n),
   baseLine x.days.isSome (4000*min 185 (n-180)),numbers notice 55121,knownDollars fund,
   quarterDate a ⟨x.reportYear,6,1⟩,taxLine a "Department may prescribe regulations."]
end RebateNotice

def reportingNotice (answer : RequestResponse) : RebateNotice :=
  ⟨2025,⟨true,false,true,true,false,some ⟨2025,5,1⟩,0⟩,none,none,false,false,
   [],true,answer,[],⟨2025,7,16⟩,0,0⟩

set_option maxRecDepth 8000 in
theorem rebate_cure_choices :
    (reportingNotice .granted).ceiling=some 1000 ∧
    (reportingNotice .noRequest).ceiling=some 31000 ∧
    (reportingNotice (.denied ⟨2025,6,16⟩)).ceiling=some 20000 ∧
    (reportingNotice .undecided).ceiling=none := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
