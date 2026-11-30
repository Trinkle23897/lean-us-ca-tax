import TaxLaw.AdditionalCompanyTaxes
import TaxLaw.Options
import TaxLaw.DividendHolding

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)
open CodeConstructionLaw (Norm Plan Judgments clause sentence readPlan)

inductive Fund where
  | ordinary | privateRIC | publicRIC | reit (requiredAnnualAndPeriodicSECReports : Bool)
  deriving Repr, FromJson, ToJson, DecidableEq
def Fund.isTrust : Fund → Bool
  | .reit _ => true
  | _ => false
def Fund.classification : Fund → HeldCompany.Kind
  | .privateRIC => .privateRIC
  | .publicRIC | .reit true => .publicFund
  | _ => .regular

structure Preferences where
  fund : Fund
  proRataSameClass : Bool
  crossClassPriorityWithinEntitlementIgnoringWaivers : Bool
  onlyGreaterDistributionFromAdminSavings : Bool
  initialInvestment : Nat
  secretaryFoundInadvertenceOrReasonableCauseWithoutWillfulNeglect : Bool
  typeIdentifiedBySecretary : Bool
  reitRemedyActuallyGrantedAndEffective : Bool
  deriving Repr, FromJson, ToJson

def passes562c (x : Preferences) :=
  HeldCompany.eligibleDividend ⟨x.fund.classification,0,
    x.proRataSameClass && x.crossClassPriorityWithinEntitlementIgnoringWaivers,
    x.onlyGreaterDistributionFromAdminSavings,x.initialInvestment⟩
def couldCure (x : Preferences) :=
  x.fund.isTrust && !passes562c x &&
    (x.secretaryFoundInadvertenceOrReasonableCauseWithoutWillfulNeglect || x.typeIdentifiedBySecretary)
def dividendApproved (x : Preferences) :=
  passes562c x || (couldCure x && x.reitRemedyActuallyGrantedAndEffective)
theorem discretion_required (x : Preferences)
    (preferential : passes562c x = false) (pending : x.reitRemedyActuallyGrantedAndEffective = false) :
    dividendApproved x = false := by simp [dividendApproved,preferential,pending]

structure Liquidation where
  adoption : Date
  distribution : Date
  completion : Date
  pursuantToPlan : Bool
  deriving Repr, FromJson, ToJson
def knownDates (l : Liquidation) :=
  l.adoption.valid && l.distribution.valid && l.completion.valid && (ISO.afterMonths l.adoption 24).valid
def within24 (l : Liquidation) :=
  knownDates l && l.pursuantToPlan && ISO.within l.adoption 24 l.distribution &&
    l.distribution.stamp ≤ l.completion.stamp && ISO.within l.adoption 24 l.completion

-- Test separate statutory grounds for a single payment. The amounts under
-- overlapping grounds cannot be summed without an allocation.
structure DividendDistribution where
  preference : Preferences
  amount : Nat
  wouldBeDividend316ToNonmember : Nat
  phc542 : Bool
  liquidation : Bool
  redemption302 : Bool
  mereHolding : Bool
  regulationsAllowHoldingRedemption : Bool
  chargeableToPost1913February28Earnings : Nat
  complete : Option Liquidation
  currentEarningsIgnoringCapitalLosses : Nat
  corporateDistributeesReceipt : Nat
  allocableUPHCIWithout562b2Or316b2B : Nat
  groupConsolidatedAndSeparatePHCSchedule : Bool
  toAnotherMember : Bool
  gainRealPropertyInTaxableIncomeMissingFromCurrentEP : Nat
  deriving Repr, FromJson, ToJson

def redemptionCounts (d : DividendDistribution) :=
  d.redemption302 && (!d.mereHolding || d.preference.fund == .publicRIC ||
    d.preference.fund == .privateRIC || d.regulationsAllowHoldingRedemption)
def under562 (d : DividendDistribution) (upTo : Nat) :=
  if dividendApproved d.preference then min d.amount upTo else 0
def liquidationPHC (d : DividendDistribution) :=
  if d.phc542 && d.complete.any within24 then
    under562 d (min d.corporateDistributeesReceipt d.allocableUPHCIWithout562b2Or316b2B)
  else 0
theorem phc_liquidation_capped (d : DividendDistribution) :
    liquidationPHC d ≤ d.amount ∧ liquidationPHC d ≤ d.corporateDistributeesReceipt ∧
      liquidationPHC d ≤ d.allocableUPHCIWithout562b2Or316b2B := by
  unfold liquidationPHC under562
  split <;> try omega
  split <;> omega

def eligibleRows (d : DividendDistribution) : Plan Effect :=
  let p := d.preference
  let trust := p.fund.isTrust
  let liquidation := d.liquidation || redemptionCounts d
  let complete := d.complete.any within24
  let amount := fun (b : Bool) (n : Nat) => clause b (¬dividendApproved p) (Effect.dollars (under562 d n))
  ⟨"US:562",[
    [amount true d.wouldBeDividend316ToNonmember],
    [clause liquidation d.phc542 (.instruction "Apply non-PHC liquidation grounds.")],
    [amount (liquidation && !d.phc542) d.chargeableToPost1913February28Earnings],
    [amount (complete && !d.phc542) d.currentEarningsIgnoringCapitalLosses,
     clause (d.complete.any (!knownDates ·)) False (.review "Verify the 24-month period.")],
    [clause d.redemption302 (¬redemptionCounts d) (.instruction "Treat redemption as liquidation under (b)(1)(A).")],
    [clause (complete ∧ d.phc542) (¬dividendApproved p) (.dollars (liquidationPHC d))],
    [clause (¬passes562c p) (dividendApproved p) (.instruction "Disqualify preferential distribution.")],
    [clause (p.fund = .reit true) False (.instruction "Publicly offered REIT.")],
    [clause (d.groupConsolidatedAndSeparatePHCSchedule ∧ d.toAnotherMember) False
      (.instruction "Test the distribution under these rules as to a nonmember.")],
    [clause trust False (.instruction "Adjust current REIT earnings in the §316 computation.")],
    [clause trust False (.dollars d.gainRealPropertyInTaxableIncomeMissingFromCurrentEP)],
    [clause trust False (.instruction "Disregard §857(d)(1)(B).")],
    [clause (couldCure p) False (.instruction "Secretary may remedy the distribution."),
     clause (couldCure p ∧ p.reitRemedyActuallyGrantedAndEffective) False (.instruction "Cure applies.")],
    [clause (trust ∧ p.secretaryFoundInadvertenceOrReasonableCauseWithoutWillfulNeglect) False
      (.instruction "Individual administrative finding.")],
    [clause (trust ∧ p.typeIdentifiedBySecretary) False (.instruction "Covered type of failure.")]]⟩

structure DividendConsent where
  ownedLastDay : Bool
  fixedProportionOfAllRemainingEPAfterPreferred : Bool
  nonliquidating : Bool
  limitedPriorityBeforeFurtherEPDistributions : Bool
  filedAgreementWithCorporateReturnUnderRegulations : Bool
  thisConsent : Nat
  otherConsents : Nat
  moneyAndOtherProperty : Nat
  preferenceOnCombinedDistribution : Preferences
  -- The aggregate §316 portion of all consents. Determine this after
  -- the actual distributions and §316(b)(2), if applicable.
  amount316IfAllConsentsDistributedAtYearEnd : Nat
  required1441Or1442 : Nat
  accompanyingAuthorizedPayment : Nat
  deriving Repr, FromJson, ToJson
def consentStock (q : DividendConsent) := q.fixedProportionOfAllRemainingEPAfterPreferred && q.nonliquidating
def consentTotal (q : DividendConsent) := q.thisConsent+q.otherConsents
def aggregateCap (q : DividendConsent) := min (consentTotal q) q.amount316IfAllConsentsDistributedAtYearEnd
-- Reg. §1.565-2(c). Difference of rounded cumulative proportions
-- avoids creating a dollar when partial dividends are aggregated.
def consentShare (q : DividendConsent) (previous : Nat) :=
  let share := DRD.ratio (aggregateCap q) (consentTotal q)
  share (previous+q.thisConsent) - share previous
def deemedAfter (q : DividendConsent) (previous : Nat) : HeldCompany.Consent :=
  ⟨q.ownedLastDay && consentStock q,q.filedAgreementWithCorporateReturnUnderRegulations,
   q.thisConsent,q.required1441Or1442,q.accompanyingAuthorizedPayment,
   if dividendApproved q.preferenceOnCombinedDistribution && q.accompanyingAuthorizedPayment ≤ q.required1441Or1442
     then consentShare q previous else 0⟩
def deemed (q : DividendConsent) := deemedAfter q 0
def consentDividend (q : DividendConsent) := HeldCompany.consentAmount (deemed q)
theorem consent_not_twice (q : DividendConsent) :
    consentDividend q ≤ q.thisConsent ∧
      (q.accompanyingAuthorizedPayment < q.required1441Or1442 → consentDividend q = 0) := by
  refine ⟨?_,fun h => HeldCompany.missing_withholding (deemed q) h⟩
  unfold consentDividend HeldCompany.consentAmount
  split
  · exact Nat.min_le_left _ _
  · exact Nat.zero_le _

def consentRows (q : DividendConsent) : Plan Effect :=
  let s := deemed q
  let credited := consentDividend q
  let stock := consentStock q
  let preferred := !dividendApproved q.preferenceOnCombinedDistribution
  ⟨"US:565",[
    [clause (s.ownerLastDayEligibleStock ∧ s.consentFiledWithReturn)
      (preferred ∨ s.remittedWithConsent ≠ s.withholdingRequired) (.dollars credited)],
    [clause True False (.dollars (q.thisConsent-s.amountQualifyingIfCombinedCashAndConsents))],
    [clause preferred False (.dollars 0)],
    [clause True False (.dollars (q.thisConsent-consentShare q 0)),
     clause (consentTotal q > 0) False (.rationalDollars (aggregateCap q*q.thisConsent) (consentTotal q))],
    [clause (credited > 0) False (.instruction "Deemed year-end transactions.")],
    [clause (credited > 0) False (.dollars credited),clause (credited > 0) False (.instruction "Distribute cash.")],
    [clause (credited > 0) False (.dollars credited),clause (credited > 0) False (.instruction "Contribute to capital.")],
    [clause (credited > 0 ∧ q.moneyAndOtherProperty > 0) False (.dollars (q.moneyAndOtherProperty+q.thisConsent+q.otherConsents))],
    [clause (s.withholdingRequired > 0 ∧ credited > 0) False (.dollars s.withholdingRequired),
     clause (s.withholdingRequired > s.remittedWithConsent) False (.instruction "No valid withholding remittance."),
     clause (s.remittedWithConsent > s.withholdingRequired) False (.review "Verify the treatment of the excess remittance.")],
    [clause stock False (.instruction "Consent stock.")],
    [clause (q.nonliquidating ∧ q.limitedPriorityBeforeFurtherEPDistributions) False (.instruction "Preferred dividend.")]]⟩

def ordinaryPreference : Preferences := ⟨.ordinary,true,true,false,0,false,false,false⟩
def regularConsent (n : Nat) : DividendConsent :=
  ⟨true,true,true,false,true,n,0,20000,ordinaryPreference,n,0,0⟩
def liquidatedCompany : DividendDistribution :=
  ⟨ordinaryPreference,90000,0,true,true,false,false,false,38000,
    some ⟨⟨2023,4,30⟩,⟨2025,2,18⟩,⟨2025,4,30⟩,true⟩,50000,30000,20000,false,false,0⟩
theorem administrative_threshold :
    let f := fun n => passes562c ⟨.privateRIC,false,false,true,n,false,false,false⟩
    f 10000000 ∧ ¬f 9999999 ∧ liquidationPHC liquidatedCompany = 20000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
