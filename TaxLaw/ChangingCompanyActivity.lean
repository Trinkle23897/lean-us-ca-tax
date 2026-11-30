import TaxLaw.CompanyStateContacts
import TaxLaw.CompanyElections
import TaxLaw.BondIncomeAndFranchise
import TaxLaw.BusinessReturnsToState
import TaxLaw.YearOfFirstBusiness
import TaxLaw.ClosingBusinessCredits

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open California (Date)
open EnterpriseLaw (calendar25)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive StateYearEvent where
  | firstBusiness (day : Date) (subjectPreviouslyToChapter3 : Bool)
  | resumes (stopped resumed : Date) (interveningChapter3 : Bool)
  | restored (suspended23301 restored : Date)
  | exit (withdrawal : EnterpriseLaw.Delivered) (claim : CompanyGroupLaw.TaxPayments)
  deriving Repr, FromJson, ToJson

def startingFromIncome : StateYearEvent → Bool
  | .firstBusiness _ old | .resumes _ _ old => old
  | _ => false
def eventIn2025 : StateYearEvent → Bool
  | .firstBusiness d _ => d.valid && d.year == 2025
  | .resumes a d _ => a.valid && d.valid && d.year == 2025 && a.year+1 < d.year
  | .restored a d => a.valid && d.valid && d.year == 2025 && a.year < d.year
  | .exit w x =>
    let filed := (EnterpriseLaw.notice w).bind (·.dayUnder23331a)
    w.certificate == .foreignWithdrawal && x.info.dissolvedOrWithdrew &&
      filed.any (fun d => d.year == 2025 && d.stamp ≤ x.info.grant.stamp &&
        x.info.claim.all (fun f => d.stamp ≤ f.stamp)) &&
      x.info.lastReturnDay.stamp == 20260415

structure DeferredSourceOrder where
  reportedDeferred : Bool := false
  preventionNecessary : Bool := false
  reflectionNecessary : Bool := false
  changeIncome : Int := 0
  changeDeductions : Int := 0
  deriving Repr, FromJson, ToJson

-- Previously qualified out-of-state ordinary C corporation, all items
-- attributable here. Verify no other chapter changes, uninterrupted
-- cessation until resumption, or no later business after an exit.
structure EventReturn where
  event : StateYearEvent
  beforeBondsOrderAndExitCredit : Corp.Corporation2025
  bonds : OrdinaryBonds
  order : DeferredSourceOrder := {}
  timelyPrepayments : Nat := 0
  paidBalance : Option Date := none
  asOf : Date
  activityHistoryPlacementAndOrdersSupported : Bool
  -- Includes Schedule P, E&P, §111 recoveries and §164 timing.
  exemptionsOtherAdjustmentsAndFederalTimingSupported : Bool
  deriving Repr, FromJson, ToJson

def eventAccount (x : EventReturn) (tax : Nat) : CompanyGroupLaw.CommencementReturn :=
  ⟨startingFromIncome x.event,tax,x.timelyPrepayments,x.order.reportedDeferred,
    x.order.preventionNecessary,x.order.reflectionNecessary⟩

def canReportEvent (x : EventReturn) :=
  let u := x.beforeBondsOrderAndExitCredit
  let s := u.state
  let a := s.activities
  let allHere := match s.apportionment with | .allHere => true | _ => false
  let validOrder := (CompanyGroupLaw.startupBalance (eventAccount x 0)).2 ||
    (x.order.changeIncome == 0 && x.order.changeDeductions == 0)
  x.activityHistoryPlacementAndOrdersSupported && x.exemptionsOtherAdjustmentsAndFederalTimingSupported &&
    eventIn2025 x.event && decide (bondCategories x.bonds) && validOrder &&
    x.asOf.valid && x.asOf.stamp > 20251231 &&
    x.paidBalance.all (fun d => d.valid && 20250101 ≤ d.stamp && d.stamp ≤ x.asOf.stamp) &&
    allHere && a.daysInYear == 365 && !a.incorporatedHere && a.qualifiedHere &&
    !a.firstTaxableYearAfterSOS && a.activeForProfit && s.solicitation.isNone &&
    !s.bankOrFinancial && Imposition.ordinaryCorp u.us.liability && CorpContact.creditFree s

def approvedAtExit (x : EventReturn) : Option (Option CompanyGroupLaw.ExitCredit) :=
  match x.event with
  | .exit _ p =>
    if p.info.grant.stamp ≤ x.asOf.stamp then (CompanyGroupLaw.offsetOnEnding p).map some else none
  | _ => some none

def taxBooksAtEvent (x : EventReturn) (available : Nat) :=
  let u := x.beforeBondsOrderAndExitCredit
  let interest := if startingFromIncome x.event then incomeInterest x.bonds else franchiseInterest x.bonds
  let s := {u.state with businessAboveTMT := available}
  {u with
    federalAdjustment := u.federalAdjustment + federalInterest x.bonds, state := s,
    stateAdjustmentBeforeSourcing := u.stateAdjustmentBeforeSourcing + interest +
      x.order.changeIncome - x.order.changeDeductions}

structure ActivityAssessment where
  chapter2Regular : Nat
  chapter3AfterOffset : Nat
  firstUnder23151_1 : Option Nat
  deferredNetChange : Int
  exitCredit : Option CompanyGroupLaw.ExitCredit
  exitCreditUsed : Nat
  afterPrepayments : Nat
  resumptionDeadlineAndDelinquency : Option (Nat × Bool)
  taxes : CompanyTaxes
  deriving Repr, ToJson, DecidableEq

def assessAtEvent (x : EventReturn) : Option ActivityAssessment := do
  guard (canReportEvent x)
  let award ← approvedAtExit x
  let u := taxBooksAtEvent x ((award.map (·.total)).getD 0)
  let r ← (Corp.calculate u).toOption
  let c := r.california
  guard (award.isNone || (c.tmt == 0 && u.state.businessAboveTMT ≤ 5000000))
  let minimum := c.minimum.toNat
  let regular := c.regular.toNat
  let tax := c.tax.toNat
  let base : ActivityAssessment :=
    ⟨regular,0,none,x.order.changeIncome-x.order.changeDeductions,award,c.credits.toNat,
      tax-x.timelyPrepayments,none,companyTaxLines r⟩
  if startingFromIncome x.event then
    let source ← (EnterpriseLaw.stateIncome ⟨calendar25,false,false,false,c.taxable.toNat,minimum⟩).join
    guard (regular == source.bothChapters)
    let next := CompanyGroupLaw.startupBalance (eventAccount x tax)
    return {base with
      chapter2Regular := minimum, chapter3AfterOffset := source.chapter3AfterOffset,
      firstUnder23151_1 := some 2026, afterPrepayments := next.1}
  match x.event with
  | .firstBusiness .. => return {base with firstUnder23151_1 := some 2025}
  | .resumes _ date _ =>
    let bill : CompanyLife.Resume := ⟨2025,true,true,false,date,⟨2026,4,15⟩,0,tax,minimum⟩
    let paid := if x.timelyPrepayments ≥ tax then some calendar25.ends else x.paidBalance
    let result ← (CompanyGroupLaw.resumeBill ⟨bill,paid,x.asOf⟩).join
    return {base with resumptionDeadlineAndDelinquency := result.dueDateAndDelinquency}
  | .restored suspension day =>
    let restored ← taxOnRestoration ⟨suspension,calendar25.begins,day,.previousYear 0,minimum,regular,0⟩
    guard (restored.1 == regular)
    return base
  | .exit .. => return base

def corporationActivityRule (k : String) (q : EventReturn) : Option (Resolution ActivityAssessment) :=
  if ["US:11","23151.1","23153","23201","23202","23203","23204","23224.5","23225","23226",
      "23281","23282","23331","23501","23503","24272"].contains k then
    (assessAtEvent q).map fun r => .onlyWhen true r r else none
theorem corporationActivity_cases (k : String) (q : EventReturn) (v : ActivityAssessment) :
    resolve (corporationActivityRule k) q = some v ↔ permits (corporationActivityRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
