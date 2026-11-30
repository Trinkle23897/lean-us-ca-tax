import TaxLaw.LicenseShare
import TaxLaw.CountyAgencyShares

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)
open California.Statute (plusDays)

structure SalesCompensation where
  fiscalStart : Nat
  notification : Date
  directorAdditionalYear : Option Nat
  revisedNoticeEstimate : Bool
  -- Finance estimates after applicable growth. First entry is July–September.
  estimatedCountywideLossByQuarter : List Nat
  estimatedThisAgencyLoss : Nat
  thisAgencyPreviouslyPaid : Nat
  thisAgencyRecalculated : Nat
  priorTrueUpApplies : Bool
  allUpwardAdjustments : Nat
  compensationAvailableToCorrect : Nat
  allReturnedToERAF : Nat
  recoveryTransfer : Option Date
  lostThroughExchangePeriod : Nat
  depositedOverPeriod : Nat
  allUnpaidLosses : Nat
  fiscalRecoveryBalance : Nat
  estimatedClosureCost : Nat
  deriving Repr, ToJson, FromJson

def compensationYears (q : SalesCompensation) :=
  max (Supp.fiscal q.notification) (q.directorAdditionalYear.getD 0)

def salesProgramYear (q : SalesCompensation) :=
  q.notification.valid && 2004 <= q.fiscalStart && q.fiscalStart <= compensationYears q

def affectedQuarters (q : SalesCompensation) :=
  let y := Supp.fiscal q.notification
  if q.fiscalStart < y then 4 else if q.fiscalStart > y then 0
  else 1 + ((q.notification.month + 5) % 12) / 3

def adjustedSalesLoss (q : SalesCompensation) :=
  if salesProgramYear q then (q.estimatedCountywideLossByQuarter.take (affectedQuarters q)).sum else 0

def unpaidExchange (q : SalesCompensation) := q.lostThroughExchangePeriod - q.depositedOverPeriod

def fiscalRecoveryShare (q : SalesCompensation) : Nat × Nat :=
  let available := q.fiscalRecoveryBalance-q.estimatedClosureCost
  if available >= q.allUnpaidLosses then (unpaidExchange q,1)
  else (unpaidExchange q * available,q.allUnpaidLosses)

def recoveryRemainder (q : SalesCompensation) :=
  let (num,den) := fiscalRecoveryShare q
  (unpaidExchange q*den-num,den)

-- Sales substitution precedes the vehicle license fee exchange. Keep the
-- closing fund subsidy separate: only the residual is charged to ERAF.
def netSalesDraw (q : SalesCompensation) : Option Int := do
  guard q.notification.valid
  let active := salesProgramYear q
  guard (!active || q.estimatedCountywideLossByQuarter.length >= affectedQuarters q)
  let additional := active && q.directorAdditionalYear == some q.fiscalStart
  let (num,den) := recoveryRemainder q
  guard (!additional || (unpaidExchange q <= q.allUnpaidLosses && num % den == 0))
  let add := if additional then num/den else 0
  let correction := q.priorTrueUpApplies && 2004 < q.fiscalStart && q.fiscalStart <= compensationYears q + 1
  let top := if correction then q.allUpwardAdjustments - q.compensationAvailableToCorrect else 0
  let back := if correction then q.allReturnedToERAF else 0
  return (adjustedSalesLoss q + add + top : Nat) - (back : Int)

def exchangeAtSalesSunset (q : SalesCompensation) : List Finding :=
  let y := q.fiscalStart
  let active := salesProgramYear q
  let finish := Supp.fiscal q.notification
  let annual := active && y <= finish
  let last := annual && y == finish
  let settle := active && y >= finish
  let prior := q.priorTrueUpApplies && 2004 < y && y <= compensationYears q + 1
  let thisAgent := q.estimatedThisAgencyLoss
  let (num,d) := fiscalRecoveryShare q
  let (extra,den) := recoveryRemainder q
  let legal := unpaidExchange q <= q.allUnpaidLosses
  let poor := q.allUnpaidLosses > q.fiscalRecoveryBalance-q.estimatedClosureCost
  let set := q.directorAdditionalYear == some y
  let draw := netSalesDraw q
  let rule := instructionIf active
  [rule "Apply fiscal adjustment during temporary rate exchange.",
   balanceIf (draw.isSome && (active || prior)) (draw.getD 0) ++ reviewIf draw.isNone "Check notification, estimates, global shortage and fractional closing grant.",
   rule "Establish county sales and use tax compensation fund. Transfer required ERAF reduction.",
   rule "Apply local definitions.",
   countIf active (compensationYears q) ++ rule "From 2004 through later terminal fiscal year.",
   dateIf active q.notification ++ rule "Finance notifies tax agency under Government Code 99006.",
   countIf (active && q.directorAdditionalYear.isSome) (q.directorAdditionalYear.getD 0),
   dateIf annual ⟨y,8,15⟩ ++ amountIf annual (adjustedSalesLoss q) ++ instructionIf annual "Finance revises estimates of quarter-point loss from actual prior section 7204 remittances and projected growth.",
   rule "Treat compensation and ERAF transfers as in lieu sales and use tax.",
   instructionIf annual "Allocate to affected county and cities subject to reconciliation and final exchange.",
   dateIf annual ⟨y,9,1⟩ ++ amountIf annual thisAgent,
   shareIf annual thisAgent 2 ++ instructionIf annual "January half and May balance.",
   amountIf prior q.thisAgencyRecalculated ++ instructionIf prior "Finance reconciles earlier year with actual untransmitted receipts except final exchange years.",
   amountIf prior (q.thisAgencyRecalculated-q.thisAgencyPreviouslyPaid) ++ instructionIf prior "Pay positive difference to agency next fiscal year.",
   amountIf prior (q.thisAgencyPreviouslyPaid-q.thisAgencyRecalculated) ++ instructionIf prior "Divert overestimate from next payment to ERAF.",
   amountIf prior (q.allUpwardAdjustments-q.compensationAvailableToCorrect),
   instructionIf (annual && y+1 >= finish) "Forecast month at each quarter's start once notification likely within twelve months.",
   countIf last (affectedQuarters q) ++ instructionIf last "Once forecast for current or next quarter, revise annual estimates only through notice quarter. May revise ensuing year.",
   amountIf (last && q.revisedNoticeEstimate) (adjustedSalesLoss q),
   instructionIf settle "After exchange Finance sets closing transfers.",
   instructionIf settle "Send Fiscal Recovery Fund schedule to Controller and Joint Legislative Budget Committee.",
   amountIf settle (unpaidExchange q),
   shareIf (settle && poor && legal) num d ++ instructionIf (settle && poor) "Allocate spendable balance after closing costs proportionately.",
   instructionIf settle "Deliver schedule to each auditor.",
   shareIf (settle && poor && legal && set) extra den ++ instructionIf (settle && poor && set) "Cover residual as additional ERAF adjustment in designated year.",
   shareIf (settle && legal) num d ++ instructionIf (settle && legal) "Controller transfers from recovery fund to county compensation fund.",
   optionalDate (q.recoveryTransfer.map (plusDays 60)) ++ instructionIf q.recoveryTransfer.isSome "Pay agencies per schedule within sixty days.",
   rule "Use section 7203.1(b) exchange period.",
   instructionIf (y >= 2005) "Remove this exchange from section 96.1 prior bases.",
   rule "Observe hold-harmless rules.",
   rule "Protect excess and residual ERAF and article 4 entitlements.",
   rule "Preserve redevelopment agency allocation.",
   rule "Preserve ad valorem growth rules.",
   rule "Read prior revenue-sharing agreements with in-kind temporary substitutes."]

structure ProtectedSchoolPledge where
  totalPledgedDelinquentOtherwiseDrawn : Nat
  thisPledgersOrdinaryWeight : Nat
  allPledgersWeight : Nat
  substituteRevenueAvailable : Nat
  deriving Repr, ToJson, FromJson

def pledgedSchoolReplacement (x : ProtectedSchoolPledge) : List Finding :=
  let protectedTax := x.totalPledgedDelinquentOtherwiseDrawn
  let approved := x.substituteRevenueAvailable ≥ protectedTax && x.thisPledgersOrdinaryWeight <= x.allPledgersWeight
  [amountIf true protectedTax ++
     instructionIf true "Exclude delinquent uncollected secured taxes pledged for Government Code 6516.6 debt service from either compensation fund.",
   shareIf approved (protectedTax*x.thisPledgersOrdinaryWeight) x.allPledgersWeight ++
     instructionIf approved "Replace proportionately from nondelinquent revenue of pledging schools. Preserve countywide total." ++
     reviewIf (!approved) "Check available substitutes and pledgers' weights."]

def endExchange (year : Nat) : SalesCompensation :=
  ⟨year,⟨2015,12,1⟩,some 2015,false,[12000,18000,20000,15000],10000,
    10000,10500,false,500,300,0,none,400000,390000,100000,85000,5000⟩

theorem recovery_balance_reduces_final_education_draw :
    affectedQuarters (endExchange 2015) = 2 ∧
    netSalesDraw (endExchange 2015) = some 32000 ∧
    netSalesDraw (endExchange 2025) = some 0 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
