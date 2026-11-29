import TaxLaw.CorporateGiving
import TaxLaw.IndividualRules

namespace TaxLaw.Charity

-- §170(f)(2)–(7). Value, outstanding debt and previously taxed
-- trust income are independently determined at the contribution date.
def trustInterest (allDeductible remainder crtOrPooled annuityOrAnnualFixedPercent grantorOwns : Bool) :=
  allDeductible || (if remainder then crtOrPooled else annuityOrAnnualFixedPercent && grantorOwns)

def trustChange (deductedNonremainder ceased : Bool) (used discountedTaxedIncome : Nat) :=
  (!deductedNonremainder,if deductedNonremainder && ceased then used-discountedTaxedIncome else 0)

structure Partial where
  whole : Bool
  residenceOrFarmRemainder : Bool
  undividedPortion : Bool
  qualifiedConservation : Bool
  wouldAllowInTrust : Nat
  valueOfGift : Nat

def exceptionalPart (p : Partial) :=
  p.residenceOrFarmRemainder || p.undividedPortion || p.qualifiedConservation

def partialAmount (p : Partial) :=
  if p.whole || exceptionalPart p then p.valueOfGift else min p.valueOfGift p.wouldAllowInTrust

/-- For a term certain only. An agency-prescribed rate overrides
    the textual default. Life interests need mortality tables. -/
def termValue (afterStraightLineAndDepletion years : Nat) (authorityBps : Option Nat) :=
  (afterStraightLineAndDepletion*10000^years,(10000+authorityBps.getD 600)^years)

structure Liability where
  assumedOrSubject : Bool
  beforeAntiDuplication : Nat
  interestAfterGift : Nat
  bondFinancingBefore : Nat
  bondInterestBeforeNotTaxable : Nat

def reduceDebt (p : Liability) :=
  if p.assumedOrSubject then
    p.beforeAntiDuplication-p.interestAfterGift-min p.bondFinancingBefore p.bondInterestBeforeNotTaxable
  else p.beforeAntiDuplication

theorem liability_ceiling (p : Liability) :
    reduceDebt p ≤ p.beforeAntiDuplication ∧
    p.beforeAntiDuplication-reduceDebt p ≤ p.interestAfterGift+p.bondInterestBeforeNotTaxable := by
  unfold reduceDebt; split <;> omega

def lobby (outOfPocket churchException influencesLegislation directBusinessInterest
    avoiding162eIsPrincipalPurpose : Bool) :=
  (outOfPocket && !churchException && influencesLegislation,
   directBusinessInterest && avoiding162eIsPrincipalPurpose)

def beneficiary (directOrIndirectPersonal onlyMatchingCharitableAnnuity
    onlyCRTDistributionTrustOwnsAllGetsAll : Bool) :=
  directOrIndirectPersonal && !onlyMatchingCharitableAnnuity && !onlyCRTDistributionTrustOwnsAllGetsAll

def personalPolicy (ca personalContract transferLinkedPaymentOrExpectation : Bool) (actualPremium : Nat) :=
  let denied := personalContract && transferLinkedPaymentOrExpectation
  (denied,if denied && !ca then actualPremium else 0)

theorem premium_difference (n : Nat) :
    personalPolicy true true true n = (true,0) ∧
    personalPolicy false true true n = (true,n) := ⟨rfl,rfl⟩

def travel (noSignificantPersonalBenefit : Bool) (otherwiseAllowedCents miles : Nat) :=
  if noSignificantPersonalBenefit then otherwiseAllowedCents+14*miles else 0

def hosted (k12UnitedStates fullTime writtenProgram234 familyOrDependent reimbursed : Bool)
    (outlay : Nat) (daysByMonth : List Nat) :=
  if k12UnitedStates && fullTime && writtenProgram234 && !familyOrDependent && !reimbursed
  then min outlay (50*((daysByMonth.filter fun n => 15 ≤ n).length))
  else 0

def subsistence (aeWCRecognizedCaptain engagedSanctioned : Bool) (reasonableNecessary2025 : Nat) :=
  if aeWCRecognizedCaptain && engagedSanctioned then min 10000 reasonableNecessary2025 else 0

/-- §170(l) and RTC §24357.10 for institutional athletic seating
    rights only. The ticket price itself is always separate. -/
def seating (stateCorporate : Bool) (total tickets : Nat) :=
  if stateCorporate then (8*(total-tickets)+5)/10 else 0

theorem ticket_difference (total purchase : Nat) :
    seating false total purchase = 0 ∧ seating true total purchase ≤ total-purchase ∧
    (total = purchase → seating true total purchase = 0) := by
  simp only [seating,Bool.false_eq_true,↓reduceIte,true_and]; omega

def clothes (good conditionMinimalDisallow attachedSingleAppraisal : Bool) (value : Nat) :=
  (good && !conditionMinimalDisallow) || (value > 500 && attachedSingleAppraisal)

def automobile (over500SpecialAcknowledgementTimelyAttached uncompensatedUseException
    ordinaryProofRequiredAndSatisfied soldWithoutImprovementOrSignificantUse : Bool)
    (claim grossProceeds : Nat) :=
  if claim ≤ 500 then (if ordinaryProofRequiredAndSatisfied then claim else 0)
  else if !over500SpecialAcknowledgementTimelyAttached then 0
  else if !uncompensatedUseException && soldWithoutImprovementOrSignificantUse then min claim grossProceeds
  else claim

def specialVehicleDocument (saleOrContribution received : California.Date)
    (requiredInformation filedWithReturn : Bool) :=
  requiredInformation && filedWithReturn && saleOrContribution.valid && received.valid &&
    saleOrContribution.stamp ≤ received.stamp &&
    civilDay received ≤ civilDay saleOrContribution + 30

theorem clothing_and_cars (u e sold : Bool) (n p : Nat) (big : n > 500) :
    automobile false u e sold n p = 0 ∧ clothes false true true n = true ∧
    clothes false false true 500 = false := by
  simp [automobile,clothes,big,show ¬ n ≤ 500 by omega]

def shareBase (initialAllowedOwnersOrRegulatoryException : Bool) (first now : Nat) :=
  if initialAllowedOwnersOrRegulatoryException then min first now else 0

def deadline (first : California.Date) (died : Option California.Date) :=
  let limit := (ISO.afterMonths first 120).stamp
  min limit ((died.map California.Date.stamp).getD limit)

def fractional (endReached remainingContributedInTime substantialPossession relatedUse : Bool)
    (deduction interest : Nat) :=
  if endReached && !(remainingContributedInTime && substantialPossession && relatedUse)
    then (deduction,interest,(deduction+5)/10) else (0,0,0)

theorem fraction_recovery (done use : Bool) (n interest : Nat) :
    fractional true done false use n interest = (n,interest,(n+5)/10) ∧
      fractional true true true true n interest = (0,0,0) := by simp [fractional]

def ipcTenths (year : Nat) :=
  if year = 0 || year > 12 then 0 else min 10 (max 1 (12-year))

def creditIP (qualifiedNoticeEligibleDonee withinTenYearsLegalLifeAllocable : Bool)
    (index income reported6050L : Nat) :=
  if qualifiedNoticeEligibleDonee && withinTenYearsLegalLifeAllocable then
    pct (min income reported6050L) (ipcTenths index) else 0

def extraIP (initial accumulated current : Nat) :=
  (accumulated+current-initial) - (accumulated-initial)

theorem ip_offset (base income added : Nat) :
    (income-base)+extraIP base income added = (income+added)-base ∧
    extraIP base income added ≤ added ∧ (income+added ≤ base → extraIP base income added = 0) := by
  unfold extraIP; omega

/-- RTC §17275.4 list of specified District of Massachusetts complaints.
    A guilt finding alone is insufficient. -/
def complaints := ["19-CR-10081-IT","19-CR-10078-RWZ","19-CR-10075-MLW","19-CR-10074-NMG",
  "19-cr-10079-RWZ","1:19-cr-10117","1:19-cr-10115","19-cr-10131","1:19-cr-10116","1-19-cr-10080"]

structure Admissions where
  taxYearBegin : Nat
  coveredSchoolKeyGiftOrEdgeBusinessPayment : Bool
  complaintAsChargedInMassachusetts : String
  finalTitle18GuiltArisingFromComplaint : Bool
  unlawfulDeductionFoundInGuiltOrByFTB : Bool

def barred (p : Admissions) :=
  20140101 ≤ p.taxYearBegin && p.coveredSchoolKeyGiftOrEdgeBusinessPayment &&
    complaints.contains p.complaintAsChargedInMassachusetts &&
    p.finalTitle18GuiltArisingFromComplaint && p.unlawfulDeductionFoundInGuiltOrByFTB

def tsunami (stamp : Nat) (cashIndianOcean20041226ReliefAllowed elected : Bool) :=
  if 20050101 ≤ stamp && stamp ≤ 20050131 && cashIndianOcean20041226ReliefAllowed && elected
  then 20041231 else stamp

end TaxLaw.Charity
