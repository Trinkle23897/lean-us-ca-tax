import TaxLaw.MethodsForFarmsAndBusiness
import TaxLaw.StatementYear
import TaxLaw.QualificationThroughCoverage

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California
namespace AnnualRevenue
deriving instance Repr, ToJson, FromJson for Alt.Accrual, Alt.Payment
end AnnualRevenue

structure TransmissionGain where
  transaction : Date := ⟨2020,1,1⟩
  qualifiesPropertyOrInterest : Bool := false
  verticallyIntegrated : Bool := false
  independentCompany : Bool := false
  election : Bool := false
  realized : Nat := 0
  purchasedWithinFourYears : Nat := 0
  costUsedBefore : Nat := 0
  recapture : Nat := 0
  remainingGain : Nat := 0
  purchaseOrIntentionNotice : Option Date := none
  deriving Repr, ToJson, FromJson

def spreadsUtilityGain (s : TransmissionGain) :=
  s.transaction.valid && s.qualifiesPropertyOrInterest && s.independentCompany && s.election &&
    s.transaction.year < (if s.verticallyIntegrated then 2021 else 2008)

def immediateUtilityGain (s : TransmissionGain) :=
  min (s.recapture + s.remainingGain) (s.realized - (s.purchasedWithinFourYears - s.costUsedBefore))

/-- Numerator over eight. Count the transaction year in the spreading period. -/
def utilityPortion (s : TransmissionGain) (year : Nat) :=
  let now := immediateUtilityGain s
  let deferred := s.recapture + s.remainingGain - now
  if spreadsUtilityGain s && s.transaction.year ≤ year && year < s.transaction.year + 8 then
    deferred + if year == s.transaction.year then 8*now else 0
  else 0

def transmissionRules451 (s : TransmissionGain) : List Finding :=
  let applicable := spreadsUtilityGain s
  let rule := instructionIf applicable
  let gain := s.recapture + s.remainingGain
  let now := immediateUtilityGain s
  let deferred := gain - now
  let totalHere := utilityPortion s 2025
  let still := s.transaction.year ≤ 2025 && 2025 < s.transaction.year + 8
  [shareIf applicable totalHere 8,
   amountIf applicable now,
   amountIf applicable s.purchasedWithinFourYears,
   amountIf applicable s.costUsedBefore,
   shareIf (applicable && still) deferred 8,
   amountIf applicable gain,
   amountIf applicable s.recapture,
   amountIf applicable s.remainingGain,
   dateIf s.transaction.valid s.transaction,
   rule "Transmission property.",
   rule "Stock or partnership interest in principally transmission business.",
   instructionIf s.independentCompany "Independent buyer required.",
   rule "Test independent transmission company.",
   rule "FERC-approved independent provider.",
   rule "Alternative two-part FERC test.",
   rule "Transaction authorization or order confirms nonmarket participant.",
   rule "Timely provider control by authorization deadline and within four years after year-end.",
   rule "Texas commission alternatives.",
   rule "State-law approved independent entity.",
   rule "Subdivision or affiliate under such operational control.",
   rule "Apply acquisition rules.",
   rule "Exempt utility property.",
   rule "Generation, transmission, distribution or sale of electricity.",
   rule "Production, transmission, distribution or sale of natural gas.",
   rule "Control acquisition if principal business qualifying.",
   rule "U.S. location required.",
   instructionIf s.verticallyIntegrated "Qualified utility status on transaction date extends sale cutoff through 2020.",
   rule "FPA §3(23) transmitting utility.",
   rule "FPA §3(22) electric utility.",
   rule "Count consolidated affiliates' purchases.",
   rule "Assessment rule for elected recognized gain.",
   optionalDate (s.purchaseOrIntentionNotice.map (fun d => ISO.afterMonths d 36)),
   rule "Allow affected deficiency despite other bar for that period.",
   rule "Purchase requires §1012 unadjusted cost basis.",
   rule "Elect as prescribed.",
   instructionIf applicable "Exclude §453 installment treatment."]

structure AnnualRevenueTiming where
  receipt : Date := ⟨2025,12,15⟩
  cash : Bool := false
  item : Alt.Accrual := ⟨none,none,none,false,false,false⟩
  statements : Alt.Statements := ⟨false,false,false,false,false⟩
  otherStatementAuthorized : Bool := false
  card : Option EntityIncomeLaw.CardTiming := none
  kind : Alt.Payment := .unscheduled
  exceptionAuthorized : Bool := false
  fullInclusionPermissible : Bool := false
  advancePaid : Nat := 0
  statementPortionOrNonAFSEarnings : Nat := 0
  nonAFSEarnedMethodAuthorized : Bool := false
  deferralElected : Bool := false
  ceases : Bool := false
  secretaryContinuation : Bool := false
  tipStatement : Option Date := none
  cropDestruction : Option Nat := none
  usuallyLaterCrop : Bool := false
  electCrop : Bool := false
  cattle : Option EntityIncomeLaw.TimingElection := none
  utilityServiceYear : Option Nat := none
  qualifiedDepositFrozenYearEnd : Bool := false
  creditedWithPriorDeferral : Nat := 0
  netWithdrawn : Nat := 0
  availableIgnoringPenalty : Nat := 0
  eligibleIndividualPrizeNoServices : Bool := false
  lumpSumAlternative : Bool := false
  prizeYears : Nat := 0
  optionDays : Nat := 0
  transmission : Option TransmissionGain := none
  deriving Repr, ToJson, FromJson

def qualifyingStatements (x : AnnualRevenueTiming) :=
  Alt.selectAFS x.statements != .absent || x.otherStatementAuthorized

/-- One ordinary item. The advance and special receipts in later rows
    are separate portions, not additional taxable revenue on this item. -/
def whenRevenue451 (ca : Bool) (x : AnnualRevenueTiming) : Option Nat := do
  guard (!x.item.specialMethodOutsidePartVP)
  if x.cash then
    guard x.receipt.valid
    return x.receipt.year
  guard (!x.item.accruedSolelyByDeathInFinalPeriod)
  let cardException := ca && x.card.any EntityIncomeLaw.specifiedFee
  let ordinary := Accounts.reportYear (!qualifyingStatements x || cardException) x.item
  Alt.earlier ordinary x.utilityServiceYear

def advanceApplies451 (x : AnnualRevenueTiming) :=
  !x.cash && x.fullInclusionPermissible && (qualifyingStatements x || x.nonAFSEarnedMethodAuthorized) &&
    x.statementPortionOrNonAFSEarnings < x.advancePaid && Alt.advanceType x.exceptionAuthorized x.kind

def yearlyRevenueRules (x : AnnualRevenueTiming) : List Finding :=
  let a := x.item
  let afs := Alt.selectAFS x.statements
  let present := afs != .absent
  let covered := advanceApplies451 x
  let elected := covered && x.deferralElected && (!x.ceases || x.secretaryContinuation)
  let (now,future) := Alt.advance covered x.deferralElected x.ceases x.secretaryContinuation
    x.advancePaid x.statementPortionOrNonAFSEarnings
  let cattle := x.cattle.getD EntityIncomeLaw.cattlePeriod
  let frozen := x.qualifiedDepositFrozenYearEnd
  let current := min x.creditedWithPriorDeferral (x.netWithdrawn+x.availableIgnoringPenalty)
  let held := x.creditedWithPriorDeferral-current
  let prize := x.cash && x.eligibleIndividualPrizeNoServices && x.lumpSumAlternative &&
    x.prizeYears ≥ 10 && x.optionDays ≤ 60
  let rule := instructionIf true
  let year := fun y : Option Nat => countIf y.isSome (y.getD 0)
  [year (whenRevenue451 false x) ++ reviewIf a.specialMethodOutsidePartVP "Refer to governing special method.",
   year (whenRevenue451 false x),
   instructionIf present "AFS inclusion caps recognition year.",
   instructionIf x.otherStatementAuthorized "Other statement approved by Treasury.",
   rule "Except these cases from acceleration.",
   instructionIf (!present && !x.otherStatementAuthorized) "No qualifying statement.",
   instructionIf a.servicingContract "Mortgage servicing exception.",
   year (Alt.allEvents a),
   instructionIf a.specialMethodOutsidePartVP "Use special method. Generally keep acceleration for part V of subchapter P.",
   rule "Use first eligible statement in statutory hierarchy.",
   rule "Certified GAAP statements first.",
   instructionIf (afs == .gaapSEC) "Mandatory SEC 10-K or annual statement.",
   instructionIf (afs == .gaapAudit) "Eligible audited statement.",
   rule "Credit use.",
   rule "Proprietor or beneficiary reporting.",
   rule "Other substantial nontax use.",
   rule "Audit ranks after SEC.",
   instructionIf (afs == .gaapOtherFederal) "Other federal nontax filing ranks after required SEC and qualifying audit.",
   instructionIf (afs == .ifrsForeign) "Comparable foreign SEC and no less stringent IFRS filing after GAAP.",
   instructionIf (afs == .designated) "Designated governmental or regulatory filing last.",
   rule "Allocate contract items as for financial statement performance obligations.",
   rule "Use group statement when financial results included.",
   instructionIf covered "Accrual advance.",
   amountIf covered now,
   instructionIf elected "Effective deferral election.",
   amountIf elected now,
   amountIf elected future,
   rule "Elect by category as prescribed.",
   rule "Accounting method continues until consent to revoke.",
   instructionIf (x.ceases && !x.secretaryContinuation) "No deferral in final year.",
   rule "Apply advance definitions.",
   amountIf covered x.advancePaid,
   rule "Full current inclusion otherwise permissible.",
   rule "Part included later in statements or non-AFS regulatory earned-income test.",
   rule "Goods, services or designated items.",
   rule "Exclude following absent authorization.",
   instructionIf (x.kind == .rent) "Rent.",
   instructionIf (x.kind == .insuranceL) "Insurance premiums governed by subchapter L.",
   instructionIf (x.kind == .finance) "Financial instrument.",
   instructionIf (x.kind == .thirdPartyWarranty) "Third-party warranty or guarantee.",
   instructionIf (x.kind == .nonresidentWithholding) "§§871(a),881,1441,1442 payment.",
   instructionIf (x.kind == .property83) "§83 property.",
   instructionIf (x.kind == .otherExcepted) "Other designated exclusions.",
   dateIf x.receipt.valid x.receipt ++ instructionIf true "Earliest actual or constructive receipt or due and payable.",
   rule "Allocate using performance obligations.",
   instructionIf (!x.cash && a.accruedSolelyByDeathInFinalPeriod) "Omit death-only accrual in final period.",
   optionalDate x.tipStatement,
   countIf x.cropDestruction.isSome (Alt.cropProceedsYear x.cash x.usuallyLaterCrop x.electCrop x.receipt.year (x.cropDestruction.getD x.receipt.year)) ++ instructionIf true "Include covered natural disaster insurance and prevented planting payments.",
   amountIf x.cattle.isSome (EntityIncomeLaw.cattleIncome false cattle).2,
   instructionIf (x.cattle.isSome && cattle.principalActivityFarming) "Principal farming trade.",
   instructionIf (x.cattle.isSome && EntityIncomeLaw.replacementElection false cattle) "Election during §1033(e)(2) replacement period.",
   year (if !x.cash then x.utilityServiceYear else none),
   rule "Apply utility rules.",
   rule "Include utility services.",
   rule "Electricity, water and sewage.",
   rule "Local gas or steam.",
   rule "Communication service.",
   rule "Pipeline gas or steam transport.",
   rule "Without regard to billing conventions.",
   rule "Ignore reading cycle.",
   rule "Ignore actual or permitted billing cycle.",
   amountIf frozen current,
   amountIf frozen x.netWithdrawn,
   amountIf frozen x.availableIgnoringPenalty,
   amountIf frozen held ++ instructionIf frozen "Treat deferred interest as credited next calendar year.",
   amountIf frozen held ++ instructionIf frozen "Institution's deduction waits for holder inclusion.",
   instructionIf frozen "Year-end withdrawal prevented.",
   rule "Actual or threatened bankruptcy or insolvency.",
   rule "Related state restriction arising from institutional failure or threat.",
   rule "Use §165(l) eligibility.",
   instructionIf prize "Ignore cash option for constructive receipt.",
   rule "Test qualified prize option.",
   instructionIf prize "Option on qualifying prize.",
   rule "Single payment in lieu of installments.",
   countIf prize x.optionDays,
   rule "Test prize.",
   rule "Contest, lottery, jackpot, game or similar.",
   rule "No past or future service connection.",
   countIf prize x.prizeYears,
   rule "Apply prescribed rules to wholly eligible individual pass-throughs."] ++
    whenPlanApplies x.transmission.isSome (transmissionRules451 (x.transmission.getD {}))

def cardAndMembershipRevenue (mortgage : Bool) : AnnualRevenueTiming :=
  { item := ⟨some 2026,some 2025,some 2025,mortgage,false,false⟩,
    statements := ⟨true,true,true,false,false⟩, card := if mortgage then none else some ⟨.creditCardCashAdvance,false,true,true⟩,
    kind := .services, fullInclusionPermissible := true, advancePaid := 5000,
    statementPortionOrNonAFSEarnings := 1000, deferralElected := true }

def transmitsPowerIn (y : Nat) : TransmissionGain :=
  ⟨⟨y,6,6⟩,true,true,true,true,10000000,8700000,300000,1000000,3000000,none⟩

def oldUtilityTransaction (y : Nat) : AnnualRevenueTiming := { transmission := some (transmitsPowerIn y) }

theorem specified_card_fee_turns_off_california_book_acceleration :
    whenRevenue451 false (cardAndMembershipRevenue false) = some 2025 ∧
    whenRevenue451 true (cardAndMembershipRevenue false) = some 2026 ∧
    whenRevenue451 false (cardAndMembershipRevenue true) = some 2026 := by decide +kernel

theorem closed_utility_election_still_spreads_into_2025 :
    utilityPortion (transmitsPowerIn 2018) 2025 / 8 = 300000 ∧
    utilityPortion (transmitsPowerIn 2018) 2026 = 0 ∧
    utilityPortion (transmitsPowerIn 2021) 2025 = 0 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
