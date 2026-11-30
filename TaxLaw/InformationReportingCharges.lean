import TaxLaw.TaxEducationRegistration
import TaxLaw.StatementPair
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

-- References in this module use the cited subsection, e.g. "18662(g)(1)".
def stateOnlyDocuments (statement : Bool) : List String :=
  if statement then ["18640(b)","18644(b)","18662(g)(2)"]
  else ["18640(a)","18644(a)","18662(g)(1)","18631.7(a)"]
def displacedDocuments (statement : Bool) : List String :=
  if statement then
    ["6044(e)","6050A(b)","6031(b)","6037(b)","6041A(e)","6045(d)","6051(d)","6053(b)","6053(c)"]
  else ["6044(a)(1)","6050A(a)","4101(d)","6041(b)","6041A(b)","6045(d)","6051(d)","6053(c)(1)"]
structure InformationOmission where
  subsection : String
  requiredByState : Bool
  otherIRC6724dDocument : Bool
  count : Nat
  deadline : Date
  correctBy : Option Date
  disregard : Bool
  affectedDollarsPerEntry : Nat
  reasonableCauseNoNeglect : Bool
  solelyMissingStudentTIN : Bool
  eligibleSchoolContemporaneousPerjuryCertification : Bool
  timelyButContentError : Bool
  dollarErrorsOnly : Bool
  largestDollarErrorCents : Nat
  largestWithholdingErrorCents : Nat
  electedCorrectionOrSafeHarborDisallowed : Bool
  countAllowanceAllocated : Nat
  deriving Repr, ToJson, FromJson
def stateInformationDoc (statement : Bool) (x : InformationOmission) :=
  x.requiredByState && !(displacedDocuments statement).contains x.subsection &&
    (x.otherIRC6724dDocument || (stateOnlyDocuments statement).contains x.subsection)
def informationBasis (statement : Bool) (ref : String) : Preparers.AmountBasis :=
  let five := if statement then ["6045(b)","6050K(b)","6050L(c)"]
    else ["6045(a)","6050K","6050K(a)","6050L","6050L(a)","6050L(b)"]
  let floor := if statement then ["6050H(d)","6050J(e)"] else ["6050H","6050H(a)","6050J","6050J(a)"]
  if five.contains ref then .percentage5
  else if floor.contains ref then .floorOnly
  else if !statement && ref == "6050I(a)" then .cashReturn6050I
  else if !statement && ref == "6050V" then .contractValue
  else .other
def correctionBucket (p : InformationOmission) : Preparers.Window :=
  if paidByDate p.deadline p.correctBy then .noneNeeded
  else if paidByDate (Preparers.thirtyAfter p.deadline) p.correctBy then .days30
  else if paidByDate ⟨p.deadline.year,8,1⟩ p.correctBy then .byAugust else .laterOrUncorrected
def informationFault (statement : Bool) (p : InformationOmission) : Preparers.Fault :=
  let school := p.solelyMissingStudentTIN && p.eligibleSchoolContemporaneousPerjuryCertification &&
    ["6050S(a)(1)","6050S(d)"].contains p.subsection
  let smallErrors := p.deadline.year ≥ 2026 && p.timelyButContentError && p.dollarErrorsOnly
  ⟨p.count,p.disregard,informationBasis statement p.subsection,p.affectedDollarsPerEntry,
    p.reasonableCauseNoNeglect || school,smallErrors,p.largestDollarErrorCents,p.largestWithholdingErrorCents,
    p.electedCorrectionOrSafeHarborDisallowed,correctionBucket p,p.countAllowanceAllocated⟩
structure InformationCharges where
  dueYear : Nat
  grossReceiptsPriorThreeDollars : Nat × Nat × Nat
  returnCount : Nat
  statementsDue : Nat
  returns : List InformationOmission
  statements : List InformationOmission
  otherReporting6723 : BreachCount
  rolloverExplanations402f : BreachCount
  ftbDemand : Bool
  deriving Repr, ToJson, FromJson
def coveredInformation (statement : Bool) (q : InformationCharges) :=
  (if statement then q.statements else q.returns).filter (stateInformationDoc statement)
def reportingYearCA (statement : Bool) (q : InformationCharges) : Option Preparers.Annual := do
  let docs := coveredInformation statement q
  guard (docs.all (fun d =>
    d.deadline.valid && d.deadline.year == q.dueYear && d.correctBy.all Date.valid &&
    (d.countAllowanceAllocated == 0 || (d.timelyButContentError && paidByDate ⟨q.dueYear,8,1⟩ d.correctBy))))
  let (a,b,c) := q.grossReceiptsPriorThreeDollars
  let n := if statement then q.statementsDue else q.returnCount
  let year : Preparers.Annual := ⟨a+b+c ≤ 15000000,n,docs.map (informationFault statement),true⟩
  -- Consistency checks counts and mutually exclusive relief, independently of rates.
  guard (Preparers.consistent year)
  return year
def deliberateCA2025 (f : Preparers.Fault) : Option Nat := do
  let n := f.affectedDollarsPerEntry
  match f.basis with
  | .percentage5 => return max 33000 (5*n)
  | .other | .contractValue => return max 33000 (10*n)
  | .floorOnly => return 33000
  | .cashReturn6050I => none
def normalReporting2025 (x : Preparers.Annual) :=
  let cnt := fun w => Preparers.category w x.failures
  let small := x.smallReceiptsRule
  min (if small then 600000 else 2010000)
    (min (if small then 100500 else 300000) (40*cnt .days30) +
     min (if small then 268000 else 600000) (80*cnt .byAugust) + 130*cnt .laterOrUncorrected)
def informationCharge (statement : Bool) (q : InformationCharges) : Option Nat := do
  let year ← reportingYearCA statement q
  if q.dueYear == 2026 then return Preparers.amountCents statement year
  guard (q.dueYear == 2025)
  let extra ← (year.failures.filter (·.intentionalDisregard)).mapM (fun f => do
    return Preparers.chargeable f * (← deliberateCA2025 f))
  return 100*normalReporting2025 year + extra.sum
def rolloverNoticeCents (x : BreachCount) := min 500000 (1000*unexcusedBreaches x)
def informationLiabilityRows (src : String) (q : InformationCharges) : Plan Effect :=
  let present := fun (statement : Bool) (ref : String) => (coveredInformation statement q).any (·.subsection == ref)
  let fee := fun (statement : Bool) =>
    let n := informationCharge statement q
    [clause n.isSome False (Effect.cents (n.getD 0)),
     clause n.isNone False (.review "Check due year, correction dates, separate annual limits and special transaction rates.")]
  let row := directRow
  ⟨src,[
    row true "Section 6721 annual information-return penalty." ++ fee false,
    row true "Intentional disregard without section 6041A(b) reference.",
    row true "Section 6722 annual payee-statement penalty." ++ fee true,
    row true "Disregard the section 6041A(b) and (e) references in the payee de minimis rule.",
    [clause True False (.cents (min 10000000 (5000*unexcusedBreaches q.otherReporting6723)))],
    row true "Apply section 6724 waivers, definitions and special rules subject to these changes.",
    row true "State modification of information return.",
    row true "Use the state substitutes.",
    row (present false "18640(a)") "Section 18640(a) for section 6044(a)(1).",
    row (present false "18644(a)") "Section 18644(a) for section 6050A(a).",
    row true "Exclude sections 4101(d), 6041(b), 6041A(b), 6045(d), 6051(d) and 6053(c)(1).",
    row true "Additional covered returns.",
    row (present false "18662(g)(1)") "Section 18662(g)(1).",
    row (present false "18631.7(a)") "Section 18631.7(a).",
    row true "State modification of payee statements.",
    row true "Use the state substitutes.",
    row (present true "18640(b)") "Section 18640(b) for section 6044(e).",
    row (present true "18644(b)") "Section 18644(b) for section 6050A(b).",
    row true "Exclude sections 6031(b), 6037(b), 6041A(e), 6045(d), 6051(d), 6053(b) and 6053(c).",
    row (present true "18662(g)(2)") "Include section 18662(g)(2).",
    [clause True False (.cents (rolloverNoticeCents q.rolloverExplanations402f))],
    row q.ftbDemand "Pay penalties under this part upon FTB notice and demand as for tax.",
    row (q.dueYear ≥ 2016) "Apply 2015 amendments.",
    row (q.dueYear ≥ 2026) "Apply SB 711 amendments to information returns due beginning in 2026."]⟩
def missingWithholdingDocument (statement : Bool) (year : Nat) : InformationOmission :=
  ⟨if statement then "18662(g)(2)" else "18662(g)(1)",true,false,1,⟨year,3,2⟩,
    some ⟨year,4,1⟩,false,10000,false,false,false,false,false,0,0,false,0⟩
def reportingTransition (year : Nat) : InformationCharges :=
  ⟨year,(5000000,5000000,5000000),1,1,[missingWithholdingDocument false year],
   [missingWithholdingDocument true year],⟨2,1⟩,⟨502,1⟩,true⟩
theorem following_year_information_rates :
    informationCharge false (reportingTransition 2025) = some 4000 ∧
    informationCharge true (reportingTransition 2026) = some 6000 ∧
    !stateInformationDoc true {missingWithholdingDocument true 2026 with subsection := "6037(b)", otherIRC6724dDocument := true} ∧
    rolloverNoticeCents ⟨502,1⟩ = 500000 := by decide +kernel
end TaxLaw.StateProcedureLaw
