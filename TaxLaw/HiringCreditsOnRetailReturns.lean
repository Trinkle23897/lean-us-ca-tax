import TaxLaw.RetailHiringReservations
import TaxLaw.CaliforniaMerchandiseRefunds

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
inductive RetailFrequency where
  | monthly | quarterly | other (firstDue : Date)
  deriving Repr, ToJson, FromJson
structure HiringReturn where
  request : HiringRequest
  priorUseInCents : Nat
  frequency : RetailFrequency
  periodFirst : Date
  periodLast : Date
  nominalReturnDue : Date
  returnFiled : Date
  stateAndConstitutionTax : Nat
  localTax : Nat
  districtTax : Nat
  separatelyClaimedRequired6470Prepayment : Bool
  changedEntityTypeOn : Option Date
  operationsContinue : Bool
  recipientIsConverted : Bool
  creditTransferred : Bool
  eddInformationNecessaryAndRequested : Bool
  ftbRequestsNecessaryEDDData : Bool
  recovery : RetailRecoupment
  deriving Repr, ToJson, FromJson
def salesCreditTransfer (p : HiringReturn) :=
  p.operationsContinue && p.changedEntityTypeOn.any
    (fun d => d.valid && p.request.applicant.received.stamp < d.stamp && d.stamp ≤ p.returnFiled.stamp)
def qualifiedHiringTax (p : HiringReturn) := p.stateAndConstitutionTax+p.localTax+p.districtTax
def hiringFirstYear (later : Bool) := if later then 2022 else 2021
def hiringEnd (later : Bool) : Date := ⟨hiringFirstYear later+5,4,30⟩
def firstOrFollowing (later : Bool) (p : HiringReturn) : Bool × Bool :=
  let y := hiringFirstYear later
  let spring := Date.mk y 4 30
  let last := Date.mk y 3 31
  let valid := p.periodFirst.valid && p.periodLast.valid && p.nominalReturnDue.valid &&
    p.periodFirst.stamp ≤ p.periodLast.stamp && p.periodLast.stamp ≤ p.nominalReturnDue.stamp
  let following := valid && p.periodFirst.stamp > last.stamp && p.nominalReturnDue.stamp > spring.stamp
  let first := valid && p.periodLast == last && p.nominalReturnDue == spring
  match p.frequency with
  | .monthly => (first && p.periodFirst == Date.mk y 3 1, following)
  | .quarterly => (first && p.periodFirst == Date.mk y 1 1, following)
  | .other day =>
    let annual := valid && day.valid && day.stamp ≥ spring.stamp
    (annual && day == p.nominalReturnDue,annual && p.nominalReturnDue.stamp > day.stamp)
structure HiringPosting where
  issued : Nat
  used : Nat
  remaining : Nat
  forfeited : Nat
  deriving Repr, DecidableEq
def postHiring (issued prior capacity : Nat) (expired : Bool) : HiringPosting :=
  let balance := issued-prior
  let used := min capacity balance
  let left := balance-used
  ⟨issued,used,if expired then 0 else left,if expired then left else 0⟩
theorem retail_hiring_credit_conserved (i u tax : Nat) (e : Bool) (h : u ≤ i) :
    let p := postHiring i u tax e
    u+p.used+p.remaining+p.forfeited = i ∧ p.used ≤ tax := by cases e <;> simp [postHiring] <;> omega
def recordedHiring (later : Bool) (p : HiringReturn) : Option HiringPosting := do
  let a := p.request
  let earned ← earnedHiring later a
  let transferred := later && salesCreditTransfer p && p.creditTransferred
  guard (p.recipientIsConverted == transferred && (!p.creditTransferred || transferred))
  guard (a.applicant.venue == .sales && !(later && revisedToIncome a) && a.actualReservationDollars > 0)
  let issued := 100*earned
  let period := firstOrFollowing later p
  let prepay := p.separatelyClaimedRequired6470Prepayment
  guard (p.priorUseInCents ≤ issued && withinProgram a.applicant.received a.evaluatedOn p.returnFiled &&
    (period.1 || period.2) && (!prepay || (later && ((p.frequency matches .quarterly) || period.2))) &&
    (if prepay then p.periodFirst.stamp ≤ p.returnFiled.stamp else p.periodLast.stamp ≤ p.returnFiled.stamp))
  let deadline := hiringEnd later
  let timely := p.nominalReturnDue.stamp ≤ deadline.stamp && p.returnFiled.stamp ≤ deadline.stamp
  return postHiring issued p.priorUseInCents (if timely then qualifiedHiringTax p else 0)
    (decide (a.evaluatedOn.stamp > deadline.stamp))
def retailHiringRows (src : String) (later : Bool) (p : HiringReturn) : Plan RegionalEffect :=
  let x := recordedHiring later p
  let ok := x.isSome
  let result := x.getD ⟨0,0,0,0⟩
  let period := firstOrFollowing later p
  let newForm := qualifiedHiring later p.request.applicant && p.operationsContinue &&
    paidByDate p.request.evaluatedOn p.changedEntityTypeOn
  let qualified := retailCriterion (qualifiedHiring later p.request.applicant)
  let detail := [regionalAmount ok result.issued,regionalAmount true (qualifiedHiringTax p)]
  let intro := regionalRow true "Use definitions for this hiring-credit round."
  let start := if later then [intro,retailCriterion newForm] ++ detail ++ [qualified] else [intro,qualified] ++ detail
  let applyRows := [regionalRow ok "Apply amount to qualified retail taxes for this claim." ++ regionalAmount ok result.used ++
      seek (!ok) "Check reservation, election, eligible reporting period, entity transfer, prior use and filing.",
    retailCriterion (period.1 && (p.frequency matches .monthly)),
    retailCriterion (period.1 && (p.frequency matches .quarterly)) ++
      regionalRow (later && p.separatelyClaimedRequired6470Prepayment) "Includes qualifying §6470 prepayments. Count once.",
    retailCriterion (period.1 && (p.frequency matches .other _)),
    regionalRow ok "Excess carries forward without a refund." ++ regionalAmount ok result.remaining,
    regionalRow true "Carryovers require returns both due and filed by this date." ++ dueOn true (hiringEnd later),
    regionalRow ok "Remainder forfeited after cutoff." ++ regionalAmount ok result.forfeited]
  let transfer := [regionalRow (ok && salesCreditTransfer p)
    "May transfer credit and carryover to continuing converted entity for its qualified taxes."]
  let links := [regionalRow true "No interest on credits.",
    regionalRow true "Recover erroneous credits under §6961." ++ retailRecoupmentStep p.recovery,
    regionalRow true "Despite §7056 share assignees, elections and credit amounts with FTB in agreed form."]
  let sharing := [regionalRow true "Include qualified employer or converted entity.",
    regionalAmount ok result.used,
    regionalRow p.eddInformationNecessaryAndRequested "EDD must provide necessary information in agreed form notwithstanding UIC §13018.",
    regionalRow p.ftbRequestsNecessaryEDDData "CDTFA may share necessary EDD information with FTB."]
  let fund := [regionalRow true "Hiring Credit Fund solely supports both rounds. Return unused money to General Fund." ++
                dueOn true ⟨2027,6,1⟩]
  ⟨src,start ++ applyRows ++ (if later then transfer else []) ++ links ++ (if later then sharing else []) ++
    [hiringEmergency p.request.emergencyRuleAdopted] ++ (if later then [] else fund)⟩
def lastHiringReturn (later : Bool) : HiringReturn :=
  let last := hiringEnd later
  let y := last.year
  ⟨{(shopReservation later) with evaluatedOn := ⟨y,5,1⟩},20000,.quarterly,⟨y,1,1⟩,⟨y,3,31⟩,last,last,
    110000,20000,7000,false,if later then some ⟨2023,1,1⟩ else none,later,later,later,true,false,
    {certifiedRefund with madeOrAllowed := 0}⟩
theorem final_sales_credit_filing :
    recordedHiring true (lastHiringReturn true) = some ⟨380000,137000,0,223000⟩ ∧
    recordedHiring true {(lastHiringReturn true) with returnFiled := ⟨2027,5,1⟩} = some ⟨380000,0,0,360000⟩ ∧
    recordedHiring false (lastHiringReturn false) = some ⟨500000,137000,0,343000⟩ := by decide +kernel
end TaxLaw.StateProcedureLaw
