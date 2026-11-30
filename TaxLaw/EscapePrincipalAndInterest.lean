import TaxLaw.CorrectingCountyRolls
import TaxLaw.RedeemingInInstallments

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open Secured (Moment)

/-- Follow one fiscal-year installment on a prior-year escape. Principal credits exclude interest. -/
structure EscapeTaxPlan where
  priorYearEscape : Bool
  secured : Bool
  additionalTax : Nat
  billMailed : Date
  firstDelinquency : Moment
  filedWritten : Moment
  downOn : Moment
  down : Nat
  otherTaxesChargesPaidByDown : Bool
  throughPreviousYearTimely : Bool
  nextSecondDelinquency : Date
  creditsAfterDown : List (Date × Nat)
  currentTaxesPaid : Option Date
  interestCredits : List (Date × Nat)
  assesseeFault : Bool
  closed : List Date
  asOf : Moment
  defaultOrUnsecuredDelinquency : Option Date
  ownershipChange : Option Date
  noFaultShownSubstantially : Bool
  reinstatementTenderReceived : Option Date
  collectorReinstates : Bool
  accountDefaultYear : Option Nat
  lienFiled : Bool
  paidFull : Option Moment
  defaultPenaltiesAndCosts : Nat
  processingCost : Nat
  laCounty : Bool
  timelyJanuary7 : Bool
  feetFromCenter : Nat
  deriving Repr, ToJson, FromJson
def escapeCutoff (x : EscapeTaxPlan) : Date :=
  let d := x.firstDelinquency
  if x.secured then OwnerRedemption.laterDate (if d.minute>0 then d.day else OwnerRedemption.dayBefore d.day)
    (UnsecuredBooks.lastFollowing x.billMailed)
  else OwnerRedemption.dayBefore d.day
def escapeStarts (x : EscapeTaxPlan) :=
  let limit := RollRepair.escapeDeadline x.secured x.firstDelinquency x.billMailed
  let inTime := [x.filedWritten,x.downOn].all (fun d => momentOk d && d.value≤limit && d.value≤x.asOf.value)
  x.priorYearEscape && momentOk x.firstDelinquency && x.billMailed.valid && momentOk x.asOf &&
    RollRepair.escapePlan x.additionalTax x.down inTime x.otherTaxesChargesPaidByDown
def escapeOutstanding (x : EscapeTaxPlan) (d : Date) :=
  let paid := ((x.creditsAfterDown.filter (fun p => withinProgram x.downOn.day d p.1)).map Prod.snd).sum
  x.additionalTax - x.down - paid
def escapeCharges (x : EscapeTaxPlan) (endOn : Date) : Option Rat := do
  if !x.assesseeFault then return 0
  let limit := escapeCutoff x
  let n := OwnerRedemption.monthIndex endOn - OwnerRedemption.monthIndex limit
  let balances ← (List.range n).mapM fun i => do
    let day ← Returns.following (Procedure.months {limit with day := 1} (i+1)) x.closed
    return if day.stamp≤endOn.stamp then escapeOutstanding x (OwnerRedemption.dayBefore day) else 0
  return (RollRepair.escapeMonth true balances : Rat) / 10000
def escapeYearDue (x : EscapeTaxPlan) :=
  if x.secured then OwnerRedemption.dayBefore x.nextSecondDelinquency
  else ⟨Supp.fiscal x.nextSecondDelinquency,8,31⟩
def escapeMinimum (x : EscapeTaxPlan) :=
  let balance := escapeOutstanding x ⟨Supp.fiscal x.nextSecondDelinquency,6,30⟩
  min balance ((x.additionalTax+4)/5)
def escapeCovers (x : EscapeTaxPlan) (day : Date) :=
  let beginning := escapeOutstanding x ⟨Supp.fiscal x.nextSecondDelinquency,6,30⟩
  let paid := ((x.interestCredits.filter (fun p => withinProgram x.downOn.day day p.1)).map Prod.snd).sum
  beginning - escapeOutstanding x day ≥ escapeMinimum x &&
    (escapeCharges x day).any (fun due => (paid : Rat) ≥ due)
def escapePlanRows (src : String) (x : EscapeTaxPlan) : Plan RegionalEffect :=
  let start := escapeStarts x
  let day := x.asOf.day
  let valid := start && x.nextSecondDelinquency.valid && x.closed.all Date.valid &&
    (x.creditsAfterDown ++ x.interestCredits).all (fun p => paidByDate p.1 (some x.downOn.day))
  let year := Supp.fiscal x.nextSecondDelinquency
  let initial := Supp.fiscal x.downOn.day
  let later := valid && initial<year && year≤initial+4
  let limit := escapeYearDue x
  let decider := if limit.stamp<day.stamp then limit else day
  let current := paidByDate decider x.currentTaxesPaid
  let met := current && ((x.creditsAfterDown ++ x.interestCredits).any (fun p =>
    withinProgram ⟨year,7,1⟩ decider p.1 && escapeCovers x p.1) || escapeOutstanding x ⟨year,6,30⟩==0)
  let stay := start && OwnerRedemption.landfill day x.laCounty x.timelyJanuary7 x.feetFromCenter
  let other := paidByDate day x.defaultOrUnsecuredDelinquency || paidByDate day x.ownershipChange
  let due := escapeOutstanding x day
  let missed := later && day.stamp>limit.stamp && !met
  let recover := missed && current && !other && x.throughPreviousYearTimely && x.noFaultShownSubstantially &&
    x.reinstatementTenderReceived.any (fun t => withinProgram limit day t &&
      t.stamp < (year+1)*10000+630 && escapeCovers x t)
  let good := valid && !other && x.throughPreviousYearTimely &&
    (year==initial || (later && (!missed || (recover && x.collectorReinstates))))
  let accelerated := valid && !stay && !good && due>0
  let interest := escapeCharges x day
  let june : Moment := ⟨⟨x.accountDefaultYear.getD day.year,6,30⟩,1020⟩
  let lien := start && x.accountDefaultYear.isSome && x.lienFiled
  let paid := x.paidFull.filter (fun m => momentOk m && m.value≤x.asOf.value)
  ⟨src,[regionalRow x.priorYearEscape "Give bill notice. Election runs four succeeding fiscal years." ++
    dueOn (x.billMailed.valid && momentOk x.firstDelinquency) (escapeCutoff x) ++ parcelTest start,
    regionalAmount start ((x.additionalTax+4)/5) ++ regionalAmount later (escapeMinimum x) ++ dueOn (later && !stay) limit ++
      regionalRow later "Pay all current taxes and reduce principal each year.",
    measured (valid && !stay && interest.isSome) (interest.getD 0) ++
      seek (start && (!valid || interest.isNone || stay)) "Reconcile credits, calendar and treatment of interest during suspension.",
    regionalRow good "No additional penalties." ++ regionalRow (good && x.secured) "Withhold §3371 publication.",
    regionalRow accelerated "Balance due now. End installments and report to auditor." ++ regionalAmount accelerated due ++
      regionalRow recover "Collector may reinstate on physical tender." ++ parcelTest (recover && x.collectorReinstates),
    regionalRow accelerated "Return delinquent principal with penalties and costs to current roll and adjust charge." ++
      regionalAmount accelerated (due+x.defaultPenaltiesAndCosts),
    regionalRow start "Maintain account and enter current status on roll. Collector may record §2191.3 certificate.",
    regionalRow (lien && paid.any (fun t => t.value<june.value)) "File lien release." ++
      regionalRow (lien && paid.any (fun t => t.day.stamp>june.day.stamp)) "Charge recording fees for lien and release.",
    regionalRow x.priorYearEscape "May charge actual processing cost." ++ regionalAmount x.priorYearEscape x.processingCost,
    regionalRow stay "Suspend tax. No collection or delinquency until April 10, 2030." ++ startsOn stay ⟨2030,4,10⟩]⟩
def earlyEscapeCredit : EscapeTaxPlan :=
  ⟨true,true,100000,⟨2025,3,20⟩,⟨⟨2025,4,10⟩,1020⟩,⟨⟨2025,4,21⟩,900⟩,⟨⟨2025,4,21⟩,900⟩,
    20000,true,true,⟨2026,4,10⟩,[(⟨2025,5,30⟩,20000)],none,[],true,[],⟨⟨2025,6,2⟩,1020⟩,
    none,none,false,none,false,none,false,none,0,4500,false,false,0⟩
theorem escape_interest_follows_business_day :
    escapeStarts earlyEscapeCredit = true ∧
    escapeCharges earlyEscapeCredit ⟨2025,6,1⟩ = some 600 ∧
    escapeCharges earlyEscapeCredit ⟨2025,6,2⟩ = some 1050 ∧
    escapeStarts {earlyEscapeCredit with additionalTax := 50000} = false := by decide +kernel
end TaxLaw.StateProcedureLaw
