import TaxLaw.FoundationStatusTax

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw California

inductive BlockConstraint where
  | none | blockage | closelyHeld | forcedSale
  deriving DecidableEq, Repr, ToJson, FromJson

structure FoundationShares where
  twelveMonthlyValues : List Nat
  impairment : BlockConstraint
  provenDiscount : Nat := 0
  deriving Repr, ToJson, FromJson

def FoundationShares.average (x : FoundationShares) := DRD.ratio 1 12 x.twelveMonthlyValues.sum
def FoundationShares.discount (x : FoundationShares) :=
  if x.impairment==.none then 0 else min (x.average/10) x.provenDiscount

inductive SupportType where
  | other | typeI | typeII | integratedIII | otherIII
  deriving Repr, DecidableEq, ToJson, FromJson

structure FoundationDonee where
  controlByDonorOrDisqualified : Bool := false
  privateNonoperating : Bool := false
  supportType : SupportType := .other
  disqualifiedControlsSupportedOrSupporting : Bool := false
  regulationsBar : Bool := false
  matchingCorpusAmountsPaidByEndOfNextYear : Nat := 0
  adequateEvidenceOfRedistribution : Bool := false
  deriving Repr, ToJson, FromJson

def FoundationDonee.supportBar (p : FoundationDonee) :=
  p.supportType==.otherIII || (p.supportType != .other &&
    (p.disqualifiedControlsSupportedOrSupporting || p.regulationsBar))

def FoundationDonee.passedThrough (p : FoundationDonee) (gift : Nat) :=
  p.adequateEvidenceOfRedistribution && p.matchingCorpusAmountsPaidByEndOfNextYear≥gift

def FoundationDonee.accepted (p : FoundationDonee) (gift : Nat) :=
  !p.supportBar && ((!p.controlByDonorOrDisqualified && !p.privateNonoperating) || p.passedThrough gift)

structure CharitableSetAside where
  approvedPaymentWithinFiveYears : Bool
  extendsBeyondCurrentYear : Bool
  betterProjectIfReservedApproved : Bool
  secretaryExtendedPaymentForGoodCause : Bool := false
  /-- Oldest to newest, first four applicable distributable amounts. -/
  firstFour : List Nat := []
  cashFirstFour : Nat := 0
  otherApplicableYearsSatisfied : Bool := false
  cashRequiredCurrentYear : Nat := 0
  excessCashWithinFiveYears : Nat := 0
  paidThisYear : Nat := 0
  excusedReasonableLapse : Bool := false
  timelyCashMakeup : Nat := 0
  deriving Repr, ToJson, FromJson

def CharitableSetAside.startup (c : CharitableSetAside) :=
  ((c.firstFour.zip [1,2,3,4]).map (fun z => z.1*z.2)).sum

def CharitableSetAside.short (c : CharitableSetAside) :=
  c.cashRequiredCurrentYear-c.excessCashWithinFiveYears-c.paidThisYear

def CharitableSetAside.cure (c : CharitableSetAside) :=
  c.excusedReasonableLapse && c.timelyCashMakeup≥c.short

def CharitableSetAside.permitted (c : CharitableSetAside) :=
  let approved := c.approvedPaymentWithinFiveYears ||
    (c.betterProjectIfReservedApproved && c.secretaryExtendedPaymentForGoodCause)
  let cash := c.extendsBeyondCurrentYear && c.otherApplicableYearsSatisfied && c.firstFour.length==4 &&
    5*c.cashFirstFour≥c.startup && (c.short==0 || c.cure)
  approved && (c.betterProjectIfReservedApproved || cash)

inductive FoundationPaymentPurpose where
  | purposes170c2B | exemptAsset | contribution (donee : FoundationDonee)
  | reserve (project : CharitableSetAside) | nonqualifying
  deriving Repr, ToJson, FromJson

structure QualifiedCash where
  pay : Date
  amount : Nat
  purpose : FoundationPaymentPurpose
  amountForActiveConduct : Nat := 0
  electCorpus : Nat := 0
  electOlderYears : Nat := 0
  deriving Repr, ToJson, FromJson

def QualifiedCash.counted (q : QualifiedCash) :=
  let yes := match q.purpose with
    | .purposes170c2B | .exemptAsset => true
    | .contribution p => p.accepted q.amount
    | .reserve p => p.permitted
    | .nonqualifying => false
  if yes then q.amount else 0

structure CashApplication where
  prior2024 : Nat := 0
  otherPriorElections : Nat := 0
  current2025 : Nat := 0
  corpus : Nat := 0
  deriving Repr, DecidableEq, ToJson

def applyCash (q : QualifiedCash) (prior current : Nat) (s : CashApplication) : Option CashApplication := do
  let paid := q.counted
  let old := min (prior-s.prior2024) paid
  guard (q.pay.valid2025 && q.electCorpus+q.electOlderYears≤paid-old && q.amountForActiveConduct≤paid)
  let left := paid-old-q.electCorpus-q.electOlderYears
  let used := min (current-s.current2025) left
  return ⟨s.prior2024+old,s.otherPriorElections+q.electOlderYears,s.current2025+used,
    s.corpus+q.electCorpus+(left-used)⟩

structure FoundationOperation where
  normalTestPeriodEstablished : Bool := false
  assetTestQualifying : Nat := 0
  assetTestAll : Nat := 0
  eligiblePublicAndOrganizationSupport : Nat := 0
  numberUnrelatedExemptSupporters : Nat := 0
  highestFromOneExemptSupporter : Nat := 0
  noninvestmentSupport : Nat := 0
  investmentSupport : Nat := 0
  qualifyingLongTermFacilitiesSince19690526 : Bool := false
  functionallyRelatedTrade : Bool := false
  functionallyRelatedActivity : Bool := false
  deriving Repr, ToJson, FromJson

def FoundationOperation.supportTest (o : FoundationOperation) :=
  o.numberUnrelatedExemptSupporters≥5 && o.noninvestmentSupport>0 &&
    100*o.eligiblePublicAndOrganizationSupport≥85*o.noninvestmentSupport &&
    4*o.highestFromOneExemptSupporter≤o.noninvestmentSupport && o.investmentSupport≤o.noninvestmentSupport

def FoundationOperation.assetTest (o : FoundationOperation) :=
  o.assetTestAll>0 && 100*o.assetTestQualifying≥65*o.assetTestAll

/-- IRS income test increases the direct-use base when actual qualifying
    distributions exceed the minimum investment return, up to adjusted income. -/
def FoundationOperation.ordinary (o : FoundationOperation) (minimum income payments active : Nat) :=
  o.normalTestPeriodEstablished && 100*active≥85*min income (max minimum payments) &&
    (o.assetTest || 3*active≥2*minimum || o.supportTest)

end TaxLaw.BusinessCreditsLaw
