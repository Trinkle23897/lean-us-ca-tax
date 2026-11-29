import TaxLaw.SellerDefense
namespace TaxLaw.Merchants
open SourceReading Procedure Lean
structure Dissatisfied where
  returnOrAmountUnsatisfactory : Bool
  withinApplicablePeriod : Bool
  beforeLiabilityDue : Bool
  businessDiscontinued : Bool
def determine : Article "CA:6481" :=
  ⟨direct (fun x : Dissatisfied => x.returnOrAmountUnsatisfactory && x.withinApplicablePeriod)
    (fun x => ("May determine one or more periods from returns or other information",
               x.beforeLiabilityDue && x.businessDiscontinued))⟩
inductive Service where
  | uspsSealedPrepaidRecordAddress (deposited : Date)
  | personallyProperIncludingCorporateDesignee (delivered : Date)
  | securePortal (asked noMailEvidence priorEmail : Bool) (transmitted : Date)
  | other
  deriving ToJson, FromJson, Repr
def served : Service → Option Date
  | .uspsSealedPrepaidRecordAddress d | .personallyProperIncludingCorporateDesignee d => some d
  | .securePortal asked noneHere email d => if asked || noneHere && email then some d else none
  | .other => none
def writtenService : Article "CA:6486" := ⟨onFacts served⟩
structure DefaultClock where
  inQuarter : Date
  annualEnding : Option Date
  filed : Option Date
  fraudOrIntent : Bool
  reciprocalNoticeSamePropertyUnderListedSections : Bool
def defaultEnd (d : DefaultClock) :=
  let normal := monthEndAfter (d.annualEnding.getD (quarterEnd d.inQuarter)) 1
  if d.fraudOrIntent || d.reciprocalNoticeSamePropertyUnderListedSections then none
  else some (if d.filed.isNone then months normal 96 else months (later normal d.filed) 36)
def general : Article "CA:6487" :=
  ⟨direct (fun p : Bool × DefaultClock => !p.1) (fun p => defaultEnd p.2)⟩ -- first flag is a §6452.1 return

structure Elected where
  qualifiedUse6452_1OnAcceptableTimelyOriginal : Bool
  purchaseYear : Nat
  taxYearBegan : Date
  due : Date
  filed : Date
  separatelyMarried : Bool
  spouseReportedCents : Option Nat
  reportedCents : Nat
  deficiencyCents : Nat
  fraudOrIntent : Bool
  deriving ToJson, FromJson, Repr
def qualifiesHere (q : Elected) := q.qualifiedUse6452_1OnAcceptableTimelyOriginal &&
  q.purchaseYear ≥ 2010 && q.taxYearBegan.year ≥ 2010 && q.separatelyMarried == q.spouseReportedCents.isSome
def qualifiedBase (q : Elected) := q.reportedCents + q.spouseReportedCents.getD 0
def grossGap (q : Elected) := decide (4*q.deficiencyCents > qualifiedBase q)
def electionLast (q : Elected) (count : Nat) := months (later q.due (some q.filed)) (12*count)
def electionLimit : Rule Elected Date :=
  ⟨fun q => qualifiesHere q && !q.fraudOrIntent,grossGap,fun q => electionLast q 3, fun q => electionLast q 6⟩
def useClock : Article "CA:6487.3" := ⟨asRule electionLimit⟩
theorem above_quarter_only (q : Elected) (h : 4*q.deficiencyCents = qualifiedBase q) :
    branch electionLimit q = electionLast q 3 ∧
    branch electionLimit {q with deficiencyCents := q.deficiencyCents+1} = electionLast q 6 := by
  simp only [branch,electionLimit,grossGap,qualifiedBase,electionLast] at *; grind

structure Posted where
  returnData : Elected
  notice : Service
  onlyNominalClockNoOtherExceptions : Bool
  deriving ToJson, FromJson, Repr
structure ClockAnswer where
  serviceDay : Option Date
  combinedReportedCents : Nat
  substantial : Bool
  nominalLastDay : Date
  methodAndTimeSatisfied : Bool
  deriving ToJson, DecidableEq, Repr
def testNotice (d : Posted) : Except String ClockAnswer := do
  let q := d.returnData
  if !electionLimit.trigger q || !q.taxYearBegan.valid || !q.filed.valid || !q.due.valid ||
    !d.onlyNominalClockNoOtherExceptions || q.taxYearBegan.year > q.purchaseYear ||
    q.purchaseYear > q.filed.year then
    throw "Check timely original, both separate returns, election and any overrides."
  let a := served d.notice
  if a.any (fun x => !x.valid2025 || x.stamp < q.filed.stamp) then throw "Check 2025 service date"
  let last := branch electionLimit q
  return ⟨a,qualifiedBase q,grossGap q,last,a.any (fun x => x.stamp ≤ last.stamp)⟩
def spouses (extraCents : Nat) (evidenced : Bool) : Posted :=
  ⟨⟨true,2021,⟨2021,1,1⟩,⟨2022,4,18⟩,⟨2022,4,12⟩,true,some 70000,30000,25000+extraCents,false⟩,
    .securePortal false evidenced true ⟨2025,10,2⟩,true⟩
end TaxLaw.Merchants
