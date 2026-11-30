import TaxLaw.PropertyAndTenantTests
import TaxLaw.QualificationThroughCoverage

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Funds California

structure ForeclosureTest where
  acquired : Date := ⟨2022,1,2⟩
  atDate : Date := ⟨2025,12,31⟩
  qualifiedDefaultAcquisition : Bool := false
  healthLeaseEndedWithoutDefault : Bool := false
  elected : Bool := false
  revoked : Bool := false
  extensionThroughYear : Nat := 0
  newNonqualifyingLease : Bool := false
  buildingContinued : Bool := false
  sameBuilding : Bool := false
  finishedBeforeImminentDefaultBP : Nat := 0
  nonrentalBusiness : Bool := false
  independentOrTRS : Bool := false
  /-- Prior event permanently ended status, even if later corrected. -/
  ceasedEarlier : Bool := false
  profitBasedInterest : Nat := 0
  interestPortionFromQualifiedRents : Nat := 0
  terminated : Bool := false
  terminationYear : Nat := 0
  firstREITElectionYear : Nat := 0
  revocationDate : Option Date := none
  noWillfulFilingFailure : Bool := false
  noFraud : Bool := false
  approvedReasonableCause : Bool := false
  otherFailuresRelieved : Nat := 0
  deriving Repr, ToJson, FromJson

def graceForRealty (p : ForeclosureTest) :=
  let standard := p.acquired.year + (if p.healthLeaseEndedWithoutDefault then 2 else 3)
  min (p.acquired.year+6) (max standard p.extensionThroughYear)

def eventEndsGrace (p : ForeclosureTest) :=
  p.ceasedEarlier || p.newNonqualifyingLease ||
    (p.buildingContinued && !(p.sameBuilding && p.finishedBeforeImminentDefaultBP > 1000)) ||
    (civilDay p.atDate > civilDay p.acquired+90 && p.nonrentalBusiness && !p.independentOrTRS)

def acquiredInGrace (p : ForeclosureTest) :=
  p.acquired.valid && p.atDate.valid && p.atDate.stamp >= p.acquired.stamp &&
    (p.qualifiedDefaultAcquisition || p.healthLeaseEndedWithoutDefault)

def foreclosedOn (p : ForeclosureTest) :=
  eligibleForeclosure ⟨acquiredInGrace p && p.atDate.year <= graceForRealty p && !eventEndsGrace p,p.elected,p.revoked⟩

def reelectionRevoked (p : ForeclosureTest) :=
  p.revocationDate.any (fun d => d.valid && d.year > p.firstREITElectionYear &&
    civilDay d <= civilDay ⟨d.year,1,1⟩ + 90)

def foreclosureAndTiming (p : ForeclosureTest) : List Finding :=
  let rule := instructionIf true
  let lastYear := graceForRealty p
  let day := civilDay p.atDate-civilDay p.acquired
  let acquired := acquiredInGrace p
  let ceased := eventEndsGrace p
  let eligible := foreclosedOn p
  let early := p.terminated && p.noWillfulFilingFailure && p.noFraud && p.approvedReasonableCause
  [instructionIf eligible "Property acquired after default or imminent default by bidding or otherwise. Exclude specified inventory-sale financing.",
   countIf acquired (p.acquired.year+3),
   countIf acquired lastYear,
   instructionIf ceased "Disqualifying events end status.",
   instructionIf p.newNonqualifyingLease "Bad lease or receipts after acquisition.",
   instructionIf (p.buildingContinued && !(p.sameBuilding && p.finishedBeforeImminentDefaultBP > 1000)) "Construction except finishing improvement more than ten percent complete before imminent default.",
   instructionIf (day > 90 && p.nonrentalBusiness && !p.independentOrTRS) "Bar direct business after ninetieth day.",
   rule "Disregard activities consistent with qualifying real property rents.",
   instructionIf p.elected "Timely election." ++ instructionIf p.revoked "Revocation bars future election for property.",
   rule "Health care exception.",
   instructionIf p.healthLeaseEndedWithoutDefault "Qualifying termination without default.",
   rule "Modified grace.",
   countIf (p.healthLeaseEndedWithoutDefault && acquired) (p.acquired.year+2),
   rule "Multiple authorized extensions for orderly disposition.",
   countIf acquired (p.acquired.year+6),
   rule "For qualifying health properties disregard certain income from operator.",
   rule "Existing lease when facility acquired and renewal on existing terms.",
   rule "Replacement lease.",
   rule "Original in force then.",
   rule "No greater benefit.",
   rule "Qualified health care property.",
   rule "Facility.",
   rule "Necessary or incidental property.",
   rule "Enumerated facilities and qualifying Medicare operator where applicable.",
   rule "Interest.",
   rule "Profit-based amounts generally excluded except fixed proportion of receipts or sales.",
   rule "Exclude applicable proportion when debtor's income depends on profits.",
   rule "Qualified-rent exception.",
   rule "Mortgage debtor substantially leases all property interests and substantially all operating income from leasing.",
   rule "Qualified tenant rents.",
   amountIf true (p.profitBasedInterest - p.interestPortionFromQualifiedRents) ++ instructionIf true "Exclude only portion outside exception.",
   instructionIf p.terminated "Terminate from first failed year forward.",
   instructionIf (reelectionRevoked p) "Revoke after first election year no later than ninetieth day after year start.",
   countIf p.terminated (p.terminationYear + 5),
   instructionIf early "Early reelection after termination.",
   instructionIf p.noWillfulFilingFailure "No willful late return.",
   instructionIf p.noFraud "No fraudulent misstatement.",
   instructionIf p.approvedReasonableCause "Reasonable cause accepted without willful neglect.",
   rule "Other failure relief.",
   rule "Failures outside gross-income and asset tests.",
   rule "Reasonable cause without willful neglect.",
   amountIf true (50000*p.otherFailuresRelieved)]

structure TrustOwners where
  firstYear : Bool := false
  qualifiedTrust : Bool := false
  disqualifiedHoldersBP : Nat := 0
  accumulatedOtherEP : Bool := false
  needsPensionLookThrough : Bool := false
  pensionStakesBP : List Nat := []
  largestHeldByThisTrustBP : Nat := 0
  dividends : Nat := 0
  unrelatedAfterDirect : Nat := 0
  allAfterDirect : Nat := 0
  sharedAppreciation : Bool := false
  appreciationGain : Nat := 0
  periodOfAppreciationMonths : Nat := 0
  ownerMonths : Nat := 0
  inventoryInEitherHands : Bool := false
  requiredBankruptcyCourtDisposition : Bool := false
  knownDefaultOrEvictionOrForeclosureIntent : Bool := false
  diligentNoKnowledge : Bool := false
  subsidiaryIsREIT : Bool := false
  subsidiaryStockBP : Nat := 0
  ceasesDisregard : Bool := false
  jointElection : Bool := false
  trsVotesBP : Nat := 0
  trsValueBP : Nat := 0
  operatesFacility : Bool := false
  licensesBrand : Bool := false
  permittedContractorBrandRights : Bool := false
  deriving Repr, ToJson, FromJson

def pensionOwnerTrace (x : TrustOwners) :=
  x.qualifiedTrust && !(x.accumulatedOtherEP && x.disqualifiedHoldersBP >= 500)

def pensionHeld (x : TrustOwners) :=
  x.needsPensionLookThrough && (x.pensionStakesBP.any (· > 2500) ||
    (x.pensionStakesBP.filter (fun n => n > 1000)).sum > 5000)

def pensionDividendUBI (x : TrustOwners) :=
  if x.qualifiedTrust && pensionHeld x && x.largestHeldByThisTrustBP > 1000 &&
    x.allAfterDirect > 0 && 20*x.unrelatedAfterDirect >= x.allAfterDirect
  then DRD.ratio x.unrelatedAfterDirect x.allAfterDirect x.dividends else 0

def taxableSubsidiary (x : TrustOwners) :=
  !x.subsidiaryIsREIT && !x.operatesFacility && (!x.licensesBrand || x.permittedContractorBrandRights) &&
    ((x.subsidiaryStockBP > 0 && x.jointElection) ||
      (x.subsidiaryStockBP != 10000 && max x.trsVotesBP x.trsValueBP > 3500))

def appreciationHolding (x : TrustOwners) :=
  let months := min x.periodOfAppreciationMonths x.ownerMonths
  if x.requiredBankruptcyCourtDisposition && !x.knownDefaultOrEvictionOrForeclosureIntent
  then max 48 months else months

def subsidiaryAndPension (x : TrustOwners) : List Finding :=
  let rule := instructionIf true
  let trace := pensionOwnerTrace x
  let held := pensionHeld x
  let trs := taxableSubsidiary x
  let sub := !trs && x.subsidiaryStockBP == 10000
  [rule "Closely held test under §542(a)(2).",
   rule "Modify §544.",
   rule "Omit partner attribution.",
   rule "Substitute ownership for PHC qualification.",
   instructionIf x.firstYear "Ignore holder-count and closely held rules first election year.",
   instructionIf trace "Look through §401(a) trust pro rata by actuarial interest.",
   instructionIf (!trace && x.qualifiedTrust) "Specified disqualified holders and pre-REIT accumulated earnings.",
   instructionIf (trace && x.needsPensionLookThrough) "Exclude PHC status for company qualifying by look-through.",
   amountIf x.qualifiedTrust (pensionDividendUBI x),
   amountIf x.qualifiedTrust x.unrelatedAfterDirect,
   amountIf x.qualifiedTrust x.allAfterDirect,
   instructionIf (x.allAfterDirect > 0 && 20*x.unrelatedAfterDirect >= x.allAfterDirect) "At least five percent unrelated.",
   rule "Pension-held definition.",
   instructionIf held "Needs look-through and predominantly pension owned.",
   rule "Predominance.",
   instructionIf (x.pensionStakesBP.any (· > 2500)) "One qualified trust over one quarter.",
   ratioIf x.qualifiedTrust ((x.pensionStakesBP.filter (fun p => p > 1000)).sum) 10000,
   rule "§401(a) and exempt under §501(a).",
   rule "Qualified subsidiary.",
   instructionIf sub "Disregard separate corporation.",
   instructionIf sub "Attribute items, assets and liabilities to trust.",
   instructionIf sub "Wholly owned, other than taxable subsidiary.",
   instructionIf x.ceasesDisregard "Deemed incorporation of assets and liabilities immediately before cessation.",
   amountIf x.sharedAppreciation x.appreciationGain,
   rule "Apply for §856(c).",
   countIf x.sharedAppreciation (min x.periodOfAppreciationMonths x.ownerMonths),
   instructionIf (x.sharedAppreciation && x.inventoryInEitherHands) "§1221(a)(1) property.",
   rule "Apply under §857(b)(6).",
   rule "Sale at recognition.",
   rule "Attribute owner expenditures.",
   countIf x.sharedAppreciation (appreciationHolding x),
   rule "Title 11 sale.",
   rule "Court jurisdiction.",
   rule "Required or approved plan.",
   rule "Exceptions.",
   rule "Acquisition with eviction or foreclosure intent.",
   rule "Known or foreseeable default.",
   rule "Shared appreciation.",
   rule "Provision connected with realty-backed obligation.",
   rule "Rights to share sale gain or value increase.",
   rule "Appreciation of secured realty.",
   rule "Reference collateral realty.",
   rule "Reasonable diligence rule.",
   rule "Ownership records meet §857(f)(1).",
   rule "No knowledge or reason to know closely held.",
   instructionIf x.diligentNoKnowledge "Deemed ownership compliance.",
   rule "Taxable subsidiary.",
   instructionIf trs "Taxable subsidiary other than REIT.",
   rule "Trust holds stock directly or indirectly.",
   instructionIf x.jointElection "Both elect and continuing election.",
   rule "Joint consent required to revoke. No consent of Secretary required.",
   rule "Include qualifying second-tier entities.",
   ratioIf true x.trsVotesBP 10000,
   ratioIf true x.trsValueBP 10000,
   rule "Exclude qualified subsidiary. Omit prescribed straight debt from value.",
   rule "Excluded businesses.",
   instructionIf x.operatesFacility "Direct or indirect lodging or health operation.",
   instructionIf x.licensesBrand "Direct or indirect brand licensor.",
   instructionIf x.permittedContractorBrandRights "Rights provided to approved operator for owned or leased facility.",
   rule "Definitions.",
   rule "Lodging under §856(d)(9)(D).",
   rule "Health facility under §856(e)(6)."]

structure TrustDebt where
  underlyingStraightTerms : Bool := false
  timingOnly : Bool := false
  unconditionalPayment : Bool := false
  yieldChangeBP : Nat := 0
  annualYieldBP : Nat := 0
  issuePriceTotal : Nat := 0
  faceTotal : Nat := 0
  prepaidMonths : Nat := 0
  customaryDefaultOrPrepayment : Bool := false
  issuerCompanyOrPartnership : Bool := false
  relatedOtherHoldingsBP : Nat := 0
  independentDebtExclusion : Bool := false
  partnershipDebt : Bool := false
  partnershipBP : Nat := 0
  partnership75GrossTest : Bool := false
  debtValue : Nat := 0
  currencyGain : Nat := 0
  realtyFX : Bool := false
  passiveFX : Bool := false
  securitiesTrading : Bool := false
  identifiedHedge : Bool := false
  deriving Repr, ToJson, FromJson

def yieldSmall (x : TrustDebt) := x.yieldChangeBP <= 25 || 20*x.yieldChangeBP <= x.annualYieldBP
def smallIssueTerms (x : TrustDebt) := max x.issuePriceTotal x.faceTotal <= 1000000 && x.prepaidMonths <= 12
def straightExcepted (x : TrustDebt) :=
  x.underlyingStraightTerms && !(x.issuerCompanyOrPartnership && x.relatedOtherHoldingsBP > 100) &&
    (x.unconditionalPayment || x.customaryDefaultOrPrepayment || (x.timingOnly && (yieldSmall x || smallIssueTerms x)))

def exemptDebtValue (x : TrustDebt) :=
  if x.independentDebtExclusion || straightExcepted x || (x.partnershipDebt && x.partnership75GrossTest)
    then x.debtValue
  else if x.partnershipDebt then DRD.ratio x.partnershipBP 10000 x.debtValue else 0

def debtAndCurrency (x : TrustDebt) : List Finding :=
  let rule := instructionIf true
  let narrow := x.identifiedHedge || (!x.securitiesTrading && x.realtyFX)
  let broad := narrow || (!x.securitiesTrading && x.passiveFX)
  [rule "Excluded from §856(c)(4)(B)(iv)(III) value test.",
   instructionIf (straightExcepted x) "Qualified straight debt.",
   rule "Individual or estate loan.",
   rule "Unrelated §467 agreement.",
   rule "Rental obligations.",
   rule "Nonprofit-dependent state, local, DC, foreign or Puerto Rico securities.",
   rule "REIT securities.",
   rule "Other authorized arrangements.",
   rule "Apply modified §1361(c)(5) omitting eligible creditor condition.",
   rule "Permitted contingencies.",
   rule "Timing contingency.",
   ratioIf true x.yieldChangeBP 10000 ++ instructionIf (yieldSmall x) "Change at most higher of 25 basis points and five percent of yield.",
   instructionIf (smallIssueTerms x) "Both totals at most one million and at most twelve months prepaid unaccrued interest.",
   instructionIf x.customaryDefaultOrPrepayment "Customary default or prepayment terms.",
   rule "Corporate or partnership issuer override.",
   rule "Other securities outside exceptions held by trust and controlled taxable subsidiaries.",
   instructionIf (x.issuerCompanyOrPartnership && x.relatedOtherHoldingsBP > 100) "Aggregate above one percent bars straight debt exception.",
   rule "Partnership interests.",
   rule "Exclude interest itself.",
   rule "Attribute proportionate assets.",
   rule "Ownership measurement.",
   rule "Include relevant partnership securities, exclude permitted exceptions.",
   rule "Debt at §1272(a)(4) adjusted issue price.",
   rule "Partnership debt outside general exemption.",
   shareIf x.partnershipDebt (x.debtValue*x.partnershipBP) 10000,
   amountIf x.partnershipDebt (exemptDebtValue x),
   rule "Secretary may treat arrangement as outside security definition.",
   rule "Currency gains.",
   amountIf true (if broad then x.currencyGain else 0) ++ rule "Exclude from 95 percent test.",
   amountIf true (if narrow then x.currencyGain else 0) ++ rule "Exclude from 75 percent test.",
   rule "Real estate exchange gains.",
   rule "§988 gain attributable to real estate activity.",
   rule "§856(c)(3) item.",
   rule "Acquiring or owning realty-secured obligations.",
   rule "Becoming or remaining obligor on such debt.",
   rule "§987 QBU gain.",
   rule "Unit separately meets seventy-five-percent income test.",
   rule "And seventy-five-percent asset test quarterly.",
   rule "Prescribed currency items.",
   rule "Passive exchange gain.",
   rule "Include realty exchange gain.",
   rule "§988 gain attributable to qualifying activity.",
   rule "§856(c)(2) item.",
   rule "Owning or acquiring obligations.",
   rule "Becoming or being obligor.",
   rule "Prescribed currency gain.",
   amountIf (x.securitiesTrading && !x.identifiedHedge) x.currencyGain ++ instructionIf (x.securitiesTrading && !x.identifiedHedge) "Dealing or substantial regular securities trading qualifies for neither test."]

/-- Annual aggregates include all applicable items. Supplementary inquiries
    can classify individual items without adding them to those totals twice. -/
structure TrustConditions where
  annual : RealtyStatus
  tenant : Option LeasedRealty := none
  foreclosure : Option ForeclosureTest := none
  owners : Option TrustOwners := none
  debt : Option TrustDebt := none
  deriving Repr, ToJson, FromJson

def reitQualificationRules (x : TrustConditions) : List Finding :=
  List.flatten [realtyEligibility x.annual,
    whenPlanApplies x.tenant.isSome (rentsOfREIT (x.tenant.getD (tenantServiceExample 2000))),
    whenPlanApplies x.foreclosure.isSome (foreclosureAndTiming (x.foreclosure.getD {})),
    whenPlanApplies x.owners.isSome (subsidiaryAndPension (x.owners.getD {})),
    whenPlanApplies x.debt.isSome (debtAndCurrency (x.debt.getD {}))]

def predominantlyRetirement (high : Nat) : TrustOwners :=
  { qualifiedTrust := true, needsPensionLookThrough := true, pensionStakesBP := [1900,high,1300],
    largestHeldByThisTrustBP := 1300, dividends := 20000, unrelatedAfterDirect := 5000, allAfterDirect := 100000 }

def trustAtTRSLimit (year : Nat) : TrustConditions :=
  { annual := increasedSubsidiaryAssets year, owners := some (predominantlyRetirement 1801) }

def afterTenantDefault (bp : Nat) : ForeclosureTest :=
  { qualifiedDefaultAcquisition := true, elected := true, buildingContinued := true, sameBuilding := true,
    finishedBeforeImminentDefaultBP := bp }

def trustContractorCharges (n : Nat) : TrustConditions :=
  { annual := {trust := (soldHouse 7).testsBeforeSale}, tenant := some (tenantServiceExample n),
    foreclosure := some (afterTenantDefault 1001),
    debt := some {
      underlyingStraightTerms := true, timingOnly := true, yieldChangeBP := 26, annualYieldBP := 520,
      debtValue := 200000, currencyGain := 25000, passiveFX := true} }

theorem predominance_requires_strict_majority_but_unrelated_floor_inclusive :
    pensionDividendUBI (predominantlyRetirement 1800) = 0 ∧
    pensionDividendUBI (predominantlyRetirement 1801) = 1000 := by decide +kernel

theorem completing_repossessed_improvement_requires_more_than_ten_percent :
    foreclosedOn (afterTenantDefault 1000) = false ∧
    foreclosedOn (afterTenantDefault 1001) = true := by decide +kernel
end TaxLaw.CorporateEarningsLaw
