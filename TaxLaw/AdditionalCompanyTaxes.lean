import TaxLaw.ReadingEveryParagraph
import TaxLaw.HoldingPurpose

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Norm Plan Judgments clause sentence readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive Effect where
  | instruction (rule : String)
  | review (question : String)
  | dollars (amount : Nat)
  | signedDollars (amount : Int)
  | cents (amount : Nat)
  | rationalDollars (numerator denominator : Nat)
  | date (day : California.Date)
  | days (number : Nat)
  | count (number : Nat)
  | ratio (numerator denominator : Nat)
  deriving Repr, ToJson, DecidableEq

-- An adjudicated contrary finding includes proof by a preponderance.
-- "No finding" is distinct from an affirmative finding of no purpose.
structure SurtaxStatus where
  phc542 : Bool
  exemptSubchapterF : Bool
  pfic1297 : Bool
  accumulateBeyondNeeds : Bool
  provedContraryByPreponderance : Bool
  mereHoldingOrInvestment : Bool
  avoidShareholderTaxByAccumulation : Option Bool
  shareholders : Nat
  deriving Repr, FromJson, ToJson

def determinative (s : SurtaxStatus) :=
  s.accumulateBeyondNeeds && !s.provedContraryByPreponderance
def disqualified532 (s : SurtaxStatus) := s.phc542 || s.exemptSubchapterF || s.pfic1297
def subject532 (s : SurtaxStatus) : Option Bool :=
  if disqualified532 s then some false
  else if determinative s then some true
  else s.avoidShareholderTaxByAccumulation

theorem mutually_exclusive (s : SurtaxStatus) (ph : s.phc542) : subject532 s = some false := by
  simp [subject532,disqualified532,ph]
theorem number_immaterial (s : SurtaxStatus) (n : Nat) :
    subject532 {s with shareholders := n} = subject532 s := rfl
theorem mere_holding_is_evidence (s : SurtaxStatus)
    (possible : disqualified532 s = false) (noExcess : determinative s = false)
    (unresolved : s.avoidShareholderTaxByAccumulation = none) :
    subject532 {s with mereHoldingOrInvestment := true} = none := by
  change subject532 s = none
  simp [subject532,possible,noExcess,unresolved]

structure Ground where
  taxCourtDeficiencyAllegingExcess : Bool
  advanceMailCertifiedOrRegistered : Bool
  advanceNoticeInformsOf531 : Bool
  assessment6861BeforeDeficiency : Bool
  deficiencyInformsOf531 : Bool
  -- Reg. §§1.534-2(d)(2), 1.534-3. Include only an extension
  -- actually granted for good cause on timely request. Enter elapsed
  -- days net of any separately established statutory tolling.
  prescribedDays : Nat
  responseDaysAfterNotification : Option Nat
  inPetition : Bool
  statedWithSufficientFacts : Bool
  deriving Repr, FromJson, ToJson

def burdenFor (x : Ground) : HeldCompany.Burden :=
  let jeopardy := x.assessment6861BeforeDeficiency && x.deficiencyInformsOf531
  ⟨x.taxCourtDeficiencyAllegingExcess,x.advanceMailCertifiedOrRegistered && x.advanceNoticeInformsOf531,
   jeopardy,max 60 (min 90 x.prescribedDays),
   if jeopardy then none else x.responseDaysAfterNotification,x.inPetition,x.statedWithSufficientFacts⟩

theorem petition_suffices (x : Ground) (early : x.assessment6861BeforeDeficiency)
    (informed : x.deficiencyInformsOf531) (petition : x.inPetition) (facts : x.statedWithSufficientFacts) :
    HeldCompany.governmentBears (burdenFor x) := by
  simp [HeldCompany.governmentBears,burdenFor,early,informed,petition,facts]

structure BusinessNeeds where
  otherReasonable : Nat
  reasonablyAnticipated : Nat
  shareholderDiedThisYearOrEarlier : Bool
  includedInGrossEstate : Bool
  maximum303 : Nat
  estateRedemptionNeedIncludingExpected : Nat
  heldByPrivateFoundationOnMay261969 : Bool
  foundationReceivedUnder4943c5 : Bool
  excessOnMay261969 : Bool
  excessThenIncludingReceivedStockAndSoleRedemptionEffect : Bool
  foundationRedemptionNeedIncludingExpected : Nat
  obligationForQualifiedRedemptionDischarged : Bool
  anticipatedProductLossUnderRegulationsAndPreTCJA172f : Nat
  deriving Repr, FromJson, ToJson

def legacyStock (n : BusinessNeeds) :=
  n.heldByPrivateFoundationOnMay261969 || n.foundationReceivedUnder4943c5
def excessHolding (n : BusinessNeeds) :=
  n.excessOnMay261969 || n.excessThenIncludingReceivedStockAndSoleRedemptionEffect
def estateNeed (n : BusinessNeeds) :=
  if n.shareholderDiedThisYearOrEarlier && n.includedInGrossEstate then
    min n.maximum303 n.estateRedemptionNeedIncludingExpected else 0
def foundationNeed (n : BusinessNeeds) :=
  if legacyStock n && excessHolding n then n.foundationRedemptionNeedIncludingExpected else 0
def reasonableNeeds (n : BusinessNeeds) :=
  HeldCompany.reasonable ⟨n.otherReasonable+n.reasonablyAnticipated,
    n.shareholderDiedThisYearOrEarlier && n.includedInGrossEstate,n.maximum303,
    n.estateRedemptionNeedIncludingExpected,foundationNeed n,
    n.anticipatedProductLossUnderRegulationsAndPreTCJA172f⟩
theorem redemption_bounds (n : BusinessNeeds) :
    estateNeed n ≤ n.maximum303 ∧
    reasonableNeeds n = n.otherReasonable + n.reasonablyAnticipated + foundationNeed n +
      n.anticipatedProductLossUnderRegulationsAndPreTCJA172f + estateNeed n := by
  refine ⟨?_, rfl⟩
  unfold estateNeed
  split <;> omega

inductive SurtaxQuestion where
  | accumulatedCharge (status : SurtaxStatus) (amount535 : Int)
  | within532 (status : SurtaxStatus)
  | purposeEvidence (status : SurtaxStatus)
  | burden534 (ground : Ground)
  | shortAccumulation (changedAnnualAccounting : Bool)
  | needs537 (facts : BusinessNeeds)
  | holdingCharge (phc542 : Bool) (amount545 : Int)
  | shortHolding (changedAnnualAccounting : Bool)
  deriving Repr, FromJson, ToJson

def surtaxPlan : SurtaxQuestion → Plan Effect
  | .accumulatedCharge s n => ⟨"US:531",[[
      clause (subject532 s = some true) False (.cents (Retained.cents .accumulated n.toNat)),
      clause (subject532 s = none) False (.review "Determine purpose under §§532–533.")]]⟩
  | .within532 s => ⟨"US:532",[
      [clause (determinative s ∨ s.avoidShareholderTaxByAccumulation = some true) (disqualified532 s)
        (.instruction "Charge for accumulation to avoid tax on own or other corporate shareholders."),
       clause (subject532 s = none) False (.review "Determine formation or use for avoidance.")],
      [clause (disqualified532 s) False (.dollars 0)],
      [clause s.phc542 False (.instruction "Personal holding company excluded.")],
      [clause s.exemptSubchapterF False (.instruction "Tax-exempt corporation excluded.")],
      [clause s.pfic1297 False (.instruction "PFIC excluded.")],
      [clause True False (.instruction "Disregard number of shareholders.")]]⟩
  | .purposeEvidence s => ⟨"US:533",[
      [clause s.accumulateBeyondNeeds s.provedContraryByPreponderance
        (.instruction "Excess determines avoidance purpose.")],
      [clause s.mereHoldingOrInvestment False (.instruction "Prima facie evidence of avoidance purpose.")]]⟩
  | .burden534 x =>
    let b := burdenFor x
    let heard := b.taxCourtExcessNeedsDeficiency
    let warned := b.notifiedByRegisteredOrCertifiedMailBeforeNotice || b.priorJeopardyAndDeficiencyWarning
    let bears := HeldCompany.governmentBears b
    ⟨"US:534",[
      [clause (heard ∧ bears) False (.instruction "Secretary bears burden for this ground."),
       clause heard bears (.instruction "No burden shift for this ground under §534.")],
      [clause heard warned (.instruction "No qualifying notice. Secretary bears burden on allegation.")],
      [clause (heard ∧ warned ∧ bears) False (.instruction "Shift only as to adequately supported grounds.")],
      [clause b.notifiedByRegisteredOrCertifiedMailBeforeNotice False (.instruction "Effective advance notice.")],
      [clause warned b.priorJeopardyAndDeficiencyWarning (.days b.prescribedResponseDays)],
      [clause b.priorJeopardyAndDeficiencyWarning False (.instruction "Deficiency notice qualifies. May state grounds in petition.")]]⟩
  | .shortAccumulation changed => sentence "US:536"
      (clause changed False (.instruction "Do not annualize under §443(b) in computing §531."))
  | .needs537 n => ⟨"US:537",[
      [clause True False (.dollars (reasonableNeeds n))],
      [clause True False (.dollars (n.reasonablyAnticipated+n.anticipatedProductLossUnderRegulationsAndPreTCJA172f))],
      [clause True False (.dollars (estateNeed n))],
      [clause True False (.dollars (foundationNeed n))],
      [clause True False (.instruction "Include reasonably anticipated redemption needs.")],
      [clause (n.shareholderDiedThisYearOrEarlier ∧ n.includedInGrossEstate) False (.dollars (estateNeed n))],
      [clause (legacyStock n ∧ excessHolding n) False (.dollars (foundationNeed n))],
      [clause (legacyStock n) False (.instruction "Qualifying foundation holding or testamentary transfer.")],
      [clause (excessHolding n) False (.instruction "Actual or recomputed excess at May 26, 1969.")],
      [clause n.obligationForQualifiedRedemptionDischarged False (.instruction "Treat discharge as redemption.")],
      [clause True False (.dollars n.anticipatedProductLossUnderRegulationsAndPreTCJA172f)],
      [clause (¬n.shareholderDiedThisYearOrEarlier) False (.instruction "Disregard subsequent qualifying redemption.")]]⟩
  | .holdingCharge phc n => sentence "US:541"
      (clause phc False (.cents (Retained.cents .holding n.toNat)))
  | .shortHolding changed => sentence "US:546"
      (clause changed False (.instruction "Do not annualize under §443(b) in computing §541."))

abbrev additionalTaxesRule := readPlan surtaxPlan
theorem additionalTaxes_cases (k : String) (q : SurtaxQuestion) (v : Judgments Effect) :
    resolve (additionalTaxesRule k) q = some v ↔ permits (additionalTaxesRule k) q v :=
  prescribed_effect _ _ _

def surplusFirm : SurtaxStatus := ⟨false,false,false,true,false,true,none,26⟩
def businessReserves : BusinessNeeds := ⟨20000,38000,true,true,48000,54000,true,false,false,true,17500,true,5000⟩
def statementGround : Ground := ⟨true,true,true,false,false,60,some 60,false,true⟩

theorem court_statement_deadline :
    HeldCompany.governmentBears (burdenFor statementGround) ∧
    ¬HeldCompany.governmentBears (burdenFor {statementGround with responseDaysAfterNotification := some 61}) ∧
    ¬HeldCompany.governmentBears (burdenFor {statementGround with statedWithSufficientFacts := false}) :=
  by decide +kernel
theorem petition_replaces_ordinary_notice :
    let j := {statementGround with assessment6861BeforeDeficiency := true,deficiencyInformsOf531 := true}
    ¬HeldCompany.governmentBears (burdenFor j) ∧
    HeldCompany.governmentBears (burdenFor {j with responseDaysAfterNotification := none,inPetition := true}) ∧
    HeldCompany.governmentBears
      (burdenFor {statementGround with prescribedDays := 90,responseDaysAfterNotification := some 90}) :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
