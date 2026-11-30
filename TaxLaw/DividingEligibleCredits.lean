import TaxLaw.PayingApplicableCredits

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open SpecialExcise (Credit)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def transferredITCBasis (c : Credit) (entireAmount : Nat) :=
  if energyITC c then
    if c == .advancedProject then entireAmount else DRD.ratio 1 2 entireAmount
  else 0

def transferRows (x : AnnualEnergyContract) : CreditRows :=
  let p := x.details
  let c := p.credit
  let reg := x.filing
  let sale := x.transfer
  let cash := (sale.map (·.cash)).getD 0
  let gross := p.asDeterminedOriginally
  let method := p.election == .transfer
  let elected := method && (grossShifting x).isSome
  let passed := (grossShifting x).getD 0
  let eligibleEntity := !listedOwner x.owner && x.owner != .electingPartnerForEntityProperty
  let vehicle := elected && ownerAtEntityLevel x.owner
  let period := productionTerm c
  let correction := (annualElection x).bind (·.review)
  let audit := elected && correction.isSome
  let excessive := (correction.map (·.excess)).getD 0
  let investment := elected && energyITC c
  let recapture := investment && sale.any (·.recoveryEvent)
  [[money elected passed, money elected (gross-passed),
    note elected "Buyer takes the transferred portion. Apply buyer's limitations including §§38 and 469",
    requireReview (method && !elected) "Verify eligible origin, no prior election, unrelated buyer under §§267 or 707(b)(1), cash, period and registration"],
   [money elected cash, note elected "Separate cash consideration from transferable credit amount"],
   [note elected "Cash required"],
   [money elected 0, note elected "Seller excludes cash receipts from gross income"],
   [money elected 0, note elected "Buyer cannot deduct the cash consideration"],
   [note vehicle "Partnership or S corporation makes the transfer election for directly held property"],
   [money vehicle cash, note vehicle "Tax-exempt income for §§705 and 1366"],
   [note (vehicle && x.owner == .partnership) "Allocate exempt income based on the otherwise eligible credit shares"],
   [money (x.owner == .electingPartnerForEntityProperty) 0],
   [clause elected False (.date ((sale.map (·.firstBuyerYearEnd)).getD reg.yearEnds)),
    note elected "First buyer tax year closing with or after the seller's credit year"],
   [clause method False (.date reg.electionDeadline), note method "Irrevocable election by the extended return deadline, subject to the enactment floor"],
   [note method "Buyer cannot retransfer any part of an acquired credit"],
   [note method "Use §6418 definitions"],
   [note elected "Eligible credit before the buyer's tax limits"]] ++
  ([Credit.station30CBusiness,.renewable,.sequestration,.nuclear,.hydrogen,.manufacturing,.cleanProduction,
    .cleanFuel,.energy,.advancedProject,.cleanInvestment,.smallAgriBiodiesel].map
      (fun code => [money (elected && c == code) gross])) ++
  [[note (period > 0) "Facility-specific renewable, carbon capture, hydrogen or clean electricity output election"],
   [note (period > 0) "Elect separately for each facility"],
   [countWhen (period > 0) period, note (period > 0) "New election each year of the original service period"],
   [note method "Neither a §39 carryforward nor a carryback can be transferred"],
   [note eligibleEntity "Taxpayer outside the listed §6417(d)(1)(A) entities"],
   [note method "Apply special rules to each transfer"],
   [note (method && reg.validPropertyYearNumber) "Prefiling registration and anti-duplication checks"],
   [clause audit False (.cents ((correction.map (·.determinationYearIncreaseCents)).getD 0)),
    note audit "Buyer pays tax increase in the determination year"],
   [money audit excessive],
   [clause audit False (.cents ((correction.map (·.extraCents)).getD 0))],
   [money (audit && p.agencyAcceptsReasonableCause) 0, note audit "Reasonable cause removes the 20 percent addition"],
   [money audit excessive],
   [money audit passed],
   [money audit (p.agencyFinalAllowable.getD 0),
    note audit "Compare with allowable property credit ignoring §38(c), including the retained portion"],
   [note investment "Special §§48,48C,48E investment-credit rules"],
   [money investment (transferredITCBasis c gross), note investment "Apply §50(c) to the seller as though the entire credit were allowed"],
   [note recapture "Apply the buyer's recapture to the transferred part and the seller's recapture to the retained part"],
   [requireReview (recapture && !sale.any (·.sellerRecoveryNotice)) "Seller must give buyer timely notice of the event"],
   [requireReview (recapture && !sale.any (·.buyerNotifiedRecapture)) "Buyer must tell seller the recapture amount for the basis adjustment"],
   [note method "No transfer for amounts under rules similar to former §46(c)(4) or §46(d) progress rules"],
   [money (method && SpecialExcise.foreignRestriction p) 0,
    note (method && p.starts.stamp > 20250704) "Specified foreign buyers barred for §§45Q,45U,45X,45Y,45Z,48E"],
   [note method "Apply Treasury anti-duplication and anti-abuse guidance"]]

inductive MonetizationIssue where
  | electivePayment (x : AnnualEnergyContract)
  | assignedCredit (x : AnnualEnergyContract)
  deriving Repr, ToJson, FromJson

def monetizationPlan : MonetizationIssue → Plan CreditEffect
  | .electivePayment x => ⟨"US:6417",payableTypes x ++ paymentPeriods x⟩
  | .assignedCredit x => ⟨"US:6418",transferRows x⟩

abbrev annualMonetizationRule := readPlan monetizationPlan
theorem annualMonetization_cases (k : String) (x : MonetizationIssue) (v : Judgments CreditEffect) :
    resolve (annualMonetizationRule k) x = some v ↔ permits (annualMonetizationRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
