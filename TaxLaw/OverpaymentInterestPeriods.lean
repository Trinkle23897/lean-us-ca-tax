import TaxLaw.MonthlyExciseBalances
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

inductive ClaimSettlement where
  | refund (approvedOn notifiedCouldFile filed : Option Date) (filedBeforeNoticeSameDay : Bool)
  | credit (underlyingInterestEnds : Date)
  deriving Repr, ToJson, FromJson
def settlementDates (q : ClaimSettlement) : Option Procedure.Settlement := do
  match q with
  | .credit day =>
    guard day.valid
    return .credit day
  | .refund approval notification filing alreadyFiled =>
    guard ([approval,notification,filing].all (fun d => d.all Date.valid))
    let notice := notification.filter fun n => filing.all fun d =>
       n.stamp < d.stamp || (n == d && !alreadyFiled)
    let d ← approval <|> notice
    return .refund d notice
structure ExportedTobaccoClaim where
  exportedTobaccoProducts : Bool
  refundOrCreditUnder : String
  claimed : Date
  disposed : Date
  deriving Repr, ToJson, FromJson
def quickExportReturn (q : ExportedTobaccoClaim) :=
  q.exportedTobaccoProducts && ["30176.1","30178.2"].contains q.refundOrCreditUnder &&
    q.claimed.valid && q.disposed.valid && q.claimed.stamp ≤ q.disposed.stamp &&
    q.disposed.stamp ≤ (California.Statute.plusDays 90 q.claimed).stamp
def promptExportRows (src : String) (q : ExportedTobaccoClaim) : Plan Effect :=
  ⟨src,[directRow (quickExportReturn q) "No interest on the exported tobacco products tax refunded or credited within 90 days."]⟩

structure InterestOnExcess where
  overpaidCents : Nat
  previouslyChargedInterestCents : Nat
  stampOrMeterPurchase : Bool
  overpaidOn : Date
  periodEnding : Date
  dueDayOfMonth : Nat
  settlement : ClaimSettlement
  agencyFoundIntentional : Bool
  agencyFoundCareless : Bool
  agreedWaiver : Option InterestWaiver
  exported : Option ExportedTobaccoClaim
  observations : Observations
  deriving Repr, ToJson, FromJson
structure CreditMonths where
  -- For timber the statute states the opening boundary (month-end).
  statutoryStart : Date
  beforeAccrual : Date
  through : Date
  monthEnd : Bool
  deriving Repr, DecidableEq
def fixedCreditDay (src : String) :=
  if ["30179","30366","46506","50142.1"].contains src then 25 else if src == "32405" then 15 else 0
def customDueDates (day : Nat) (paid : Date) (settle : Procedure.Settlement) : Option CreditMonths := do
  guard (day > 0 && day ≤ 31)
  let anchor := ExciseReimbursement.periodClose day paid
  if day == 31 then
    return ⟨California.Statute.plusDays 1 anchor,anchor,Procedure.endInterest 31 settle,true⟩
  if let some t := ExciseReimbursement.dueAccrual day paid settle then
    return ⟨t.fromDate,anchor,t.toDate,false⟩
  -- The 29th and 30th exist in some, but not all, monthly periods.
  guard (anchor.day == day)
  let stop ← match settle with
    | .credit d => some d
    | .refund approved invited => do
      let d := ExciseReimbursement.periodClose day (Procedure.earlier approved invited)
      let following := Procedure.months d 1
      guard (d.day == day && following.day == day)
      pure following
  guard ((billingMonths false anchor stop).all fun m => m.endOfCycle.day == day)
  return ⟨California.Statute.plusDays 1 anchor,anchor,stop,false⟩
def calendarForCredit (src : String) (q : InterestOnExcess) : Option CreditMonths := do
  guard (q.overpaidOn.valid && q.periodEnding.valid)
  let settle ← settlementDates q.settlement
  let event := match settle with | .credit day => day | .refund approved invited => Procedure.earlier approved invited
  guard (q.overpaidOn.stamp ≤ event.stamp)
  if src == "38606" then
    let t := ExciseReimbursement.timberAccrual (Procedure.quarterEnd q.periodEnding) settle
    return ⟨t.fromDate,t.fromDate,t.toDate,true⟩
  if ["43455","45655","55225"].contains src then
    return ← customDueDates q.dueDayOfMonth q.overpaidOn settle
  let day := fixedCreditDay src
  if day != 0 then
    let anchor := Procedure.following q.periodEnding day
    return ⟨California.Statute.plusDays 1 anchor,anchor,Procedure.endInterest day settle,false⟩
  let month := if ["40116","41105","6907"].contains src then q.overpaidOn else q.periodEnding
  let endDay := ElectronicExcise.monthEnd month
  return ⟨California.Statute.plusDays 1 endDay,endDay,Procedure.endInterest 31 settle,true⟩
def deniedNewInterest (src : String) (q : InterestOnExcess) :=
  let facts : VoluntaryDelay := ⟨q.overpaidCents,q.agencyFoundIntentional,q.agencyFoundCareless,false,none⟩
  denial facts || (["30179","30366"].contains src && q.exported.any quickExportReturn)
def excessivePaymentInterest (src : String) (q : InterestOnExcess) : Option Nat := do
  if deniedNewInterest src q then return 0
  let t ← calendarForCredit src q
  chargeByCycle false (src == "38606") t.monthEnd q.overpaidCents q.observations q.agreedWaiver t.beforeAccrual t.through
def restoredInterest (src : String) (q : InterestOnExcess) :=
  if src == "38606" then 0 else q.previouslyChargedInterestCents
def interestOnOverpaymentRows (src : String) (q : InterestOnExcess) : Plan Effect :=
  let eligible := q.overpaidCents > 0 && (src != "30179" || q.stampOrMeterPurchase)
  let isCredit := match q.settlement with | .credit .. => true | .refund .. => false
  let months := calendarForCredit src q
  let interest := excessivePaymentInterest src q
  let endBy (yes : Bool) (rule : String) := [
     clause (eligible && yes) False (Effect.instruction rule),
     clause (eligible && yes && months.isSome) False (.deadline ((months.map CreditMonths.through).getD q.overpaidOn))]
  ⟨src,[[
    clause eligible (deniedNewInterest src q) (.instruction (if src == "38606" then
       "Monthly §6591.5 interest including fractions. No refund or credit of interest previously imposed."
       else "Pay monthly §6591.5 interest. Also refund or credit interest previously imposed on this amount.")),
    clause (eligible && months.isSome) False (.deadline ((months.map CreditMonths.statutoryStart).getD q.overpaidOn)),
    clause eligible False (.cents (restoredInterest src q)),
    clause (eligible && interest.isSome) False (.cents (interest.getD 0)),
    clause (eligible && interest.isNone) False (.review "Check dates, due-day convention, partial credits or waivers and rates across a midmonth reset."),
    clause (eligible && deniedNewInterest src q) False (.instruction "The related exception bars new interest on this overpayment.")],
    directRow eligible "Use the refund or credit end date as applicable.",
    endBy (!isCredit) "Use the earlier approval or invitation to file before a claim exists, and the prescribed following-period end.",
    endBy isCredit "Stop at the interest computation date of the liability against which credit is applied."]⟩

def creditExample : InterestOnExcess :=
  ⟨120000,80,true,⟨2025,1,17⟩,⟨2025,1,31⟩,25,
    .refund (some ⟨2025,4,10⟩) (some ⟨2025,3,15⟩) (some ⟨2025,3,20⟩) false,
    false,false,none,none,ordinaryObservations⟩
def exportExample : ExportedTobaccoClaim := ⟨true,"30176.1",⟨2025,1,1⟩,⟨2025,4,1⟩⟩
theorem two_billing_months_not_three :
    excessivePaymentInterest "30366" creditExample = some 1000 ∧
    excessivePaymentInterest "40116" creditExample = some 1500 ∧
    excessivePaymentInterest "43455" creditExample = some 1500 ∧
    restoredInterest "38606" creditExample = 0 ∧
    restoredInterest "40116" creditExample = 80 ∧
    (customDueDates 30 ⟨2025,1,16⟩ (.credit ⟨2025,3,30⟩)).isNone ∧
    (customDueDates 30 ⟨2025,3,16⟩ (.credit ⟨2025,5,30⟩)).isSome := by decide +kernel
theorem blocked_and_postponed_interest :
    excessivePaymentInterest "40116" {creditExample with agreedWaiver := some ⟨⟨2025,3,1⟩,⟨2025,3,31⟩⟩} = some 1000 ∧
    excessivePaymentInterest "40116" {creditExample with agencyFoundCareless := true} = some 0 ∧
    excessivePaymentInterest "30179" {creditExample with exported := some exportExample} = some 0 ∧
    !quickExportReturn {exportExample with disposed := ⟨2025,4,2⟩} := by decide +kernel
end TaxLaw.StateProcedureLaw
