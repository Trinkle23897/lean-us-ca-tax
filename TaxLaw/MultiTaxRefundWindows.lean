import TaxLaw.FranchiseIncompleteClaims
import TaxLaw.ExciseOverpayments

namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
open ReturnsAndCollectionLaw (History sufficesAt activeHistory)
open ExciseReimbursement (Anchor RefundFacts)

-- The chapter and article belong to this tax part. Keep the article
-- start separately for references of the form "commencing with §...".
structure DeterminedBalance where
  number : Nat
  chapter : String
  article : Nat
  articleStart : String
  finalDay : Option Date
  unpaidCentsAtClaim : ExciseSecurity.Amounts
  deriving Repr,ToJson,FromJson

structure RefundAgreement where
  underSection : String
  samePeriod : Bool
  exclusiveEnd : Date
  deriving Repr,ToJson,FromJson
structure RefundWindow where
  annualSalesReturn : Bool
  periodEndOrAssessmentYear : Date
  due : Date
  overpaid : Option Date
  approval : Date
  credit : Bool
  stampOrMeterPurchase : Bool
  excessUnder60521 : Bool
  form : RefundForm
  filed : Option Date
  filedWith : Agency
  determination : Option DeterminedBalance
  subsequentPayments : List (Nat × Nat)
  agreement : Option RefundAgreement
  disability : History
  hazardousClassificationGrounds : Bool
  deriving Repr,ToJson,FromJson

structure PeriodTerms where
  provision : String
  cycle : Anchor
  chapter : String
  articles : List Nat
  starts : List String
  waiver : Option String
  waiverForCredit : Bool
def qualifyingBalance (t : PeriodTerms) (a : DeterminedBalance) :=
  !t.chapter.isEmpty && a.chapter == t.chapter &&
   (t.articles.isEmpty || t.articles.contains a.article) &&
   (t.starts.isEmpty || (t.articles.zip t.starts).contains (a.article,a.articleStart))
def finalForWindow (t : PeriodTerms) (q : RefundWindow) : Option Date := do
  let a ← q.determination
  guard (qualifyingBalance t a)
  a.finalDay
def refundPeriod (src : String) (q : RefundWindow) :=
  let endDay := q.periodEndOrAssessmentYear
  if src == "38602" || src == "40112" || (src == "6902" && !q.annualSalesReturn)
    then Procedure.quarterEnd endDay
  else if src == "30362" || src == "8128" then Procedure.monthEndAfter endDay 0
  else endDay
def startOfWindow (t : PeriodTerms) (q : RefundWindow) : Date :=
  let d := refundPeriod t.provision q
  match t.cycle with
  | .cigarette => California.Statute.plusDays 25 d
  | .liquor => Procedure.following d 15
  | .next => Procedure.monthEndAfter d 1
  | .second => Procedure.monthEndAfter d 2
  | .due => q.due
  | .rail => ⟨d.year,12,10⟩
def nominalCycleEnd (t : PeriodTerms) (q : RefundWindow) :=
  let facts : RefundFacts := ⟨refundPeriod t.provision q,q.due,none,q.overpaid.getD q.due,none,q.approval,none,false⟩
  ExciseReimbursement.normal t.cycle facts
def finalWindowEnd (t : PeriodTerms) (q : RefundWindow) :=
  let cycle := nominalCycleEnd t q
  let lastFinal := (finalForWindow t q).map (Procedure.months · 6)
  Procedure.later (Procedure.later cycle lastFinal) (q.overpaid.map (Procedure.months · 6))
def windowValid (t : PeriodTerms) (q : RefundWindow) :=
  q.periodEndOrAssessmentYear.valid && q.due.valid && q.approval.valid && q.disability.usable &&
   q.agreement.all (fun a => a.exclusiveEnd.valid) &&
   [q.filed,q.overpaid,finalForWindow t q].all (fun d => d.all (fun y => y.valid && y.stamp ≤ q.approval.stamp)) &&
   (t.provision != "30178" || q.stampOrMeterPurchase) &&
   (t.provision != "60522" || q.credit || q.excessUnder60521)
def submissionsTo (src : String) (credit : Bool) : Agency :=
  if src == "41101" || (src == "43452" && !credit) then .department else .board
def filedForm (t : PeriodTerms) (q : RefundWindow) : Option Date := do
  let d ← q.filed
  let form := if t.provision == "6902" then "6904" else ""
  guard ((t.provision == "30178" || refundFormValid form q.form) &&
    q.filedWith == submissionsTo t.provision q.credit)
  return d
def matchingAgreement (t : PeriodTerms) (q : RefundWindow) :=
  q.agreement.filter (fun a => t.waiver == some a.underSection && a.samePeriod)
def waiverPreserves (t : PeriodTerms) (q : RefundWindow) :=
  (matchingAgreement t q).any fun a =>
    if q.credit then t.waiverForCredit && (!["60522","9152"].contains t.provision || (filedForm t q).isSome)
    else (filedForm t q).any (fun d => d.stamp < a.exclusiveEnd.stamp)
def sixMonthWindow (t : PeriodTerms) (q : RefundWindow) (h : History) (day : Date) :=
  [q.overpaid,finalForWindow t q].any fun possible => possible.any fun first =>
    first.stamp ≤ day.stamp && ReturnsAndCollectionLaw.fitsPeriod .californiaSales h 6 first day
def withinExcisePeriods (t : PeriodTerms) (q : RefundWindow) (h : History) (day : Date) :=
  let history := if t.provision == "30178" then activeHistory else h
  sufficesAt .californiaSales history (startOfWindow t q) (nominalCycleEnd t q) day ||
    sixMonthWindow t q history day
def priorExciseClaim (t : PeriodTerms) (q : RefundWindow) (h : History) :=
  (filedForm t q).any fun day => withinExcisePeriods t q h day || waiverPreserves t q
def timeOpenAtApproval (t : PeriodTerms) (q : RefundWindow) (h : History) :=
  withinExcisePeriods t q h q.approval || waiverPreserves t q || priorExciseClaim t q h
-- Section 55222.1's disputed expected-duration wording does not affect
-- decisions already authorized by another, independent period.
def resolveWindow (t : PeriodTerms) (q : RefundWindow) (test : History → Bool) : Option Bool := do
  guard (windowValid t q)
  let result := test q.disability
  guard (t.provision != "55222" || result == test (actualDurationOnly q.disability))
  return result
def classDispute (t : PeriodTerms) (q : RefundWindow) :=
  t.provision == "43452" && !q.credit && q.hazardousClassificationGrounds
def timeAvailable (t : PeriodTerms) (q : RefundWindow) :=
  resolveWindow t q (timeOpenAtApproval t q)
def sixMonthCarry (t : PeriodTerms) (q : RefundWindow) :=
  t.provision == "46502" && !q.credit && windowValid t q &&
   q.determination.any (qualifyingBalance t) &&
   (filedForm t q).any (sixMonthWindow t q q.disability)
def amountAttributed (q : RefundWindow) :=
  (q.determination.map (fun b => ReturnsAndCollectionLaw.attributed b.number q.subsequentPayments)).getD 0

def generalWindowRows (src : String) (t : PeriodTerms) (q : RefundWindow) : Plan Effect :=
  let period := timeAvailable t q
  let waiver := windowValid t q && waiverPreserves t q
  let first (active : Bool) := [
    clause (active && period.isSome) False (Effect.instruction "Nominal inclusive deadline before tolling and other exceptions."),
    clause (active && period.isSome) False (.deadline (finalWindowEnd t q)),
    clause (active && period == some true) (classDispute t q)
       (.instruction "Credit or refund clears this time limit."),
    clause (active && period == some false) False (.instruction "Ordinary periods closed. Check independent exceptions."),
    clause (active && period.isNone) False (.review "Verify coverage, dates, suspension and authority."),
    clause (active && waiver && q.credit) False (.instruction "Credit relates to a period covered by the named waiver.")]
  let approval := [clause (waiver && !q.credit) (classDispute t q)
    (Effect.instruction "May approve this refund under the waiver. Claim filed before agreed expiration.")]
  let form := directRow (q.filed.isSome && !(refundFormValid "" q.form))
    "A credit or refund claim must be written and state the specific grounds."
  let later := [clause (sixMonthCarry t q) False (Effect.instruction "Claim extends to this person's later full or partial payments on this determination."),
    clause (sixMonthCarry t q) False (.cents (amountAttributed q)),
    clause (waiver && !q.credit && !sixMonthCarry t q && q.determination.any (qualifyingBalance t)) False
      (.review "Section 46502(c) refers to a six-month period in (a) or (b). Check the waiver and independent §46502.3 route.") ]
  let rows := if src == "6902" then [first (!q.annualSalesReturn && !q.credit),first (q.annualSalesReturn || q.credit),approval]
    else if ["11553","30178","41101"].contains src then [first true]
    else if ["32402","43452","45652","50140","55222"].contains src then [first true,approval,form]
    else if src == "46502" then [first true,approval,later]
    else [first true,approval]
  ⟨src,rows⟩
def ordinaryWindow : RefundWindow :=
  ⟨false,⟨2022,6,30⟩,⟨2022,7,20⟩,some ⟨2022,8,1⟩,⟨2025,12,31⟩,false,true,true,completeForm,
   some ⟨2025,7,25⟩,.board,some ⟨71,"4",2,"30201",none,⟨0,0,290⟩⟩,
   [(71,70),(72,100),(71,200)],none,activeHistory,false⟩
def tobaccoWindow : PeriodTerms := ⟨"30362",.cigarette,"4",[],[],some "30208",true⟩
theorem exclusive_waiver_end :
    let late := {ordinaryWindow with filed := some ⟨2025,7,26⟩}
    timeAvailable tobaccoWindow ordinaryWindow = some true ∧
    timeAvailable tobaccoWindow late = some false ∧
    timeAvailable tobaccoWindow {late with agreement := some ⟨"30208",true,⟨2025,7,26⟩⟩} = some false ∧
    timeAvailable tobaccoWindow {late with agreement := some ⟨"30208",true,⟨2025,7,27⟩⟩} = some true := by decide +kernel

end TaxLaw.StateProcedureLaw
