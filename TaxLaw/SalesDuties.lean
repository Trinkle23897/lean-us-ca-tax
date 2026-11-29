import TaxLaw.Diesel

namespace TaxLaw.SalesAct
open SourceReading California Lean

inductive Variant where
  | original | economic | alternative
  deriving DecidableEq

-- The 2019 alternative depends on a final judicial decision.
-- It does not become operative just because its identifier
-- sorts after that of the economic-nexus version.
structure Referral where
  paidReferralsInCA : Bool
  ad : Bool
  basedOnSales : Bool
  localWebsite : Bool
  targetedSolicitation : Bool
  previous12MonthsReferredCents : Nat
  previous12MonthsTotalCents : Nat
  establishedLackOfQualifyingReferrals : Bool

def referral (x : Referral) :=
  x.paidReferralsInCA && (!x.ad || x.basedOnSales) &&
   (!x.localWebsite || x.targetedSolicitation) &&
    x.previous12MonthsReferredCents > 1000000 && x.previous12MonthsTotalCents > 100000000 &&
    !x.establishedLackOfQualifyingReferrals

structure Collection where
  date : Date
  historicalEditionOperativeBefore2012 : Bool
  finalJudicialTrigger : Option Date
  retailer : Retail.Nexus
  rentalsOfPropertyHere : Bool
  otherSubstantialOrFederallyAllowed : Bool
  qualifyingCombinedAndControlledServices : Bool
  referralAgreement : Option Referral
  congressionalAuthorization : Bool
  recurringSubstantialMailOrdersAndStateBenefits : Bool
  independentGeneralNetworkOrdersOnly : Bool
  applicable6292or6293OrExemption : Bool
  soldForUseHere : Bool
  taxableLease : Bool
  taxableOnlyLater : Bool

def variant (x : Collection) : Option Variant :=
  if x.date.stamp ≥ 20190401 then
    some (if x.finalJudicialTrigger.any (fun d => d.stamp ≤ x.date.stamp) then .alternative else .economic)
  else if x.date.stamp < 20120915 && x.historicalEditionOperativeBefore2012 then some .original else none

def physical (x : Collection) :=
  x.retailer.officeOrPlace || Retail.representative x.retailer.representative || x.rentalsOfPropertyHere
def mailOnly (x : Collection) :=
  !physical x && x.congressionalAuthorization && x.recurringSubstantialMailOrdersAndStateBenefits

def engaged (x : Collection) (v : Variant) :=
  physical x || match v with
  | .economic => x.otherSubstantialOrFederallyAllowed || Retail.stateNexus x.retailer
  | .alternative => x.otherSubstantialOrFederallyAllowed || x.qualifyingCombinedAndControlledServices ||
      x.referralAgreement.any referral
  | .original => mailOnly x || (x.otherSubstantialOrFederallyAllowed &&
      (!x.independentGeneralNetworkOrdersOnly || x.congressionalAuthorization))

inductive WhenDue where
  | noDutyHere | sale | taxableUse | leasePayment
  deriving DecidableEq

def collecting (x : Collection) (v : Variant) : WhenDue :=
  if !x.soldForUseHere || !engaged x v || x.applicable6292or6293OrExemption then .noDutyHere
  else if x.taxableLease then .leasePayment else if x.taxableOnlyLater then .taxableUse else .sale

def atVersion (v : Variant) := direct (fun x => variant x == some v)
  (fun x => (collecting x v,collecting x v != .noDutyHere,v == .original && mailOnly x,
    "Collect from purchaser and give prescribed receipt. Mail-only restriction to Parts 1 and 1.5 when applicable. No civil-jurisdiction limitation."))

def pastDuty : Article "CA:6203" := ⟨atVersion .original⟩
def currentDuty : Article "CA:6203" := ⟨atVersion .economic⟩
def contingentDuty : Article "CA:6203" := ⟨atVersion .alternative⟩

theorem distinct_editions (x : Collection) (d : x.date.stamp ≥ 20190401) (n : x.finalJudicialTrigger = none) :
    variant x = some .economic ∧ variant x ≠ some .alternative := by simp [variant,d,n]

structure Error where
  newEconomicRegistrationNotPreviouslyRequired : Date
  goodFaithNoNeglectMeetsAgencyRequirements : Bool
  relatedAndOwnLast12Cents : Nat
  facilitator : Bool
  firstPeriodDay : Date
  lastPeriodDay : Date

def eligibleForRelief (x : Error) :=
  x.newEconomicRegistrationNotPreviouslyRequired.stamp ≥ 20190401 &&
    x.goodFaithNoNeglectMeetsAgencyRequirements && x.relatedAndOwnLast12Cents ≤ 100000000 &&
    !x.facilitator && x.firstPeriodDay.stamp ≥ 20190401 && x.lastPeriodDay.stamp ≤ 20221231

def smallRetailer : Article "CA:6203.1" := ⟨direct eligibleForRelief
  (fun _ => ("May relieve specified penalties and all or part of interest.",[6484,6511,6591]))⟩

theorem no_2025_period (x : Error) (after : 20221231 < x.lastPeriodDay.stamp) :
    eligibleForRelief x = false := by simp [eligibleForRelief,Nat.not_le.mpr after]

def zoo : Article "CA:6202.5" := ⟨direct
  (fun z : Bool × Bool × Bool => !z.1 && z.2.1 && z.2.2)
  (fun _ => "Non-zoo retailer owes use tax on species under §6010.50(b) used here after exchange with nonprofit zoo.")⟩
structure Loan where
  ucOrCSUemployee : Bool
  exclusiveUse : Bool
  chancellorOrPresidentApproved : Bool
  independentOfReceivingBusiness : Bool
  fairRentForPeriodCents : Nat
  applicablePPM : Nat
def college : Article "CA:6202.7" := ⟨direct (fun x : Loan => x.ucOrCSUemployee && x.exclusiveUse &&
    x.chancellorOrPresidentApproved && x.independentOfReceivingBusiness)
  (fun x => ppm x.fairRentForPeriodCents x.applicablePPM)⟩

def advertise : Article "CA:6205" := ⟨direct
  (fun claimsToAbsorbOmitOrRefundAnyPart : Bool => claimsToAbsorbOmitOrRefundAnyPart)
  (fun _ => "Prohibited directly or indirectly, publicly or to any customer.")⟩
def separatePrice : Article "CA:6206" := ⟨direct (fun t : WhenDue => t != .noDutyHere)
  (fun _ => "Show tax separately from price on evidence of sale.")⟩
def criminal : Article "CA:6207" := ⟨direct (fun violated : Nat => [6203,6205,6206].contains violated)
   (fun _ => "Misdemeanor")⟩

structure Purchaser where
  year : Nat
  needsSellerOr6226Permit : Bool
  directPayPermitOrOtherwiseRegistered : Bool
  untaxedSubjectCostsExcludingChapter3_5Cents : Nat
  grossBusinessReceiptsCents : Nat
  reportableUnpaidBaseExcludingReasonablePayments : Nat

def qualified (p : Purchaser) :=
  !p.needsSellerOr6226Permit && !p.directPayPermitOrOtherwiseRegistered &&
    (if p.year ≥ 2029 then p.grossBusinessReceiptsCents ≥ 10000000
     else p.untaxedSubjectCostsExcludingChapter3_5Cents > 1000000)

def remit (p : Purchaser) :=
  ("Register business names and sites. Annual return and remittance by",
    (⟨p.year+1,4,15⟩:Date),p.reportableUnpaidBaseExcludingReasonablePayments)
def buyerPresent : Article "CA:6225" := ⟨direct (fun p => 2024 ≤ p.year && p.year < 2029 && qualified p) remit⟩
def buyerFuture : Article "CA:6225" := ⟨direct (fun p => 2029 ≤ p.year && qualified p) remit⟩
def register : Article "CA:6226" := ⟨direct (fun salesForUseHere : Bool => salesForUseHere)
    (fun _ => "Retailer registers agents, distribution and sales houses, offices and other places as required.")⟩

theorem purchaser_change (p : Purchaser)
    (spend : p.untaxedSubjectCostsExcludingChapter3_5Cents = 1000000)
    (gross : p.grossBusinessReceiptsCents = 10000000)
    (a : p.needsSellerOr6226Permit = false) (b : p.directPayPermitOrOtherwiseRegistered = false) :
    qualified {p with year := 2025} = false ∧ qualified {p with year := 2029} = true := by
  simp [qualified,a,b,spend,gross]

end TaxLaw.SalesAct
