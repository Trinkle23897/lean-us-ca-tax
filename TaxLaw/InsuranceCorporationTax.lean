import TaxLaw.CaliforniaInsurerExchange

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Plan Judgments clause readPlan)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

def insuranceAmount (ok : Bool) (r : Rat) : Finding :=
  [clause (ok ∧ r.num ≥ 0) False (.rationalDollars r.num.toNat r.den),
   clause (ok ∧ r.num < 0) False (.instruction s!"Signed amount {r.num}/{r.den} dollars.")]
def insurerDividendAllowance (valid : Bool) (d : Nat) (f : Option BondLaw.InsurerPayment) : Finding :=
  let amount := f.bind (fun p => allowanceDollars p d)
  [clause valid False (.dollars d),
   clause (valid ∧ amount.isSome) False (.dollars (amount.getD 0)),
   clause (valid ∧ d > 0 ∧ amount.isNone) False (.review "Verify ownership by class and group ratios under §24410.")]
def captiveRows (x : CaptiveGroupYear) : List Finding :=
  let ready := ready24455 x
  let valid := inclusionSettled x
  let actual := actual24455 x
  let cap := inclusionCap24455 x
  let n := nextInsurerCredit x
  let g := (adjustedInsurers x).all25105
  let part := fun (f : InsurerPath → Bool) =>
    insuranceAmount ready (x.currentEP * insurerWeight (x.ownershipPaths.filter f))
  [[clause ready False (.rationalDollars cap.num.toNat cap.den),
    clause valid False (.dollars actual),
    clause (¬valid) False (.review "Verify financial statements, premium history, tax avoidance purpose, ownership and FTB inclusion.")],
   instructionIf (ready && x.insurerIs25105Member) "Insurer in the commonly controlled group.",
   instructionIf (ready && premiumTest24455 x) s!"Premium share at most {maximumPremiumPct x} percent.",
   [clause (ready ∧ x.substantialStateTaxAvoidance = some true) x.regulatoryNoAvoidance
      (.instruction "Substantial purpose of avoiding California or another state's income-based tax.")],
   insurerDividendAllowance valid actual (some x.recipient),
   instructionIf (ready && predominantlyCaptive x) "Apply the 40% test.",
   insuranceAmount ready (BondLaw.averages g false),
   [clause valid False (.dollars n.1),clause valid False (.dollars n.2.1),clause valid False (.dollars n.2.2)],
   instructionIf ready "Use the statutory insurer and group definitions.",
   insuranceAmount ready (BondLaw.averages g true),insuranceAmount ready (investmentAttributed x),
   instructionIf x.recipient.constitutionalInsurerIncludingOutOfState "Article XIII, §28 insurer regardless of place of business.",
   instructionIf x.insurerIs25105Member "Apply §25105.",
   instructionIf ready "Determine the combined group under §§25101 and 25110.",
   instructionIf (ready && predominantlyCaptive x) "More than half by unweighted related premiums or an applicable risk measure.",
   insuranceAmount ready (proRata24455 x),part (fun p => !p.throughInsurers && !p.throughControlledPartners),
   part (·.throughInsurers),part (·.throughControlledPartners),
   instructionIf x.regulatoryNoAvoidance "Apply the FTB determination negating substantial avoidance purpose.",
   instructionIf true "Preserve severable provisions and applications."]

def recognizedNow (x : InsurerTransaction) (year : Nat) :=
  (((insurerRecognition x).filter (fun p => p.1 == year)).map Prod.snd).getD 0
def originallyDeferred (x : InsurerTransaction) :=
  match event24465 x with
  | .openDeferral _ | .dispositionYear _ | .includeAtReportingFailure _ => true
  | _ => false
def transferRows24465 (x : InsurerTransaction) : List Finding :=
  let ready := qualifiedTransfer24465 x
  let effect := ready && inForce24465 x && !grantedInsurerRelief x
  let trade := effect && ordinaryInsurerExchange x
  let special := trade && x.event != .contribution && protected368 x.protectedType
  let release := special && !appreciatedTransfer x
  let e := x.changes
  let defer := trade && originallyDeferred x
  let notified := assessmentFromCure e
  let endOn := earliestDisposition e
  let early := acceleratedYear e
  let recognized := (insurerRecognition x).getD (0,0)
  let split := effect && insurerSplit x
  let liq := ready && liquidationH x
  let trigger := defer && endOn.isSome && early.isNone
  [[clause (trade ∧ x.event ≠ .contribution) release (.dollars (initialInsurerGain x)),
    clause (effect ∧ (insurerRecognition x).isSome) False (.instruction s!"Recognize {recognized.2} dollars in {recognized.1}."),
    clause (¬ready) False (.review "Verify insurer status, regulations, asset character, dates, basis and group membership.")],
   [clause special (appreciatedTransfer x) (.instruction "Apply protected-form treatment.")],
   instructionIf (special && x.protectedType == .triangular368a2DorE) "Specified triangular exchange.",
   instructionIf (special && match x.protectedType with | .reportingConsolidation _ => true | _ => false)
     "Transfer of the 80%-owned insurer for reporting or consolidation.",
   instructionIf (special && x.protectedType == .publicParentStock) "Public parent stock.",
   instructionIf (special && appreciatedTransfer x && activelyTransferred x) "Test the active-business deferral.",
   amountIf (trade && appreciatedTransfer x) (initialInsurerGain x),
   amountIf defer (initialInsurerGain x),
   [clause trigger False (.date (endOn.getD x.transferred))],
   instructionIf (trade && x.enteredGroupByThisTransaction) "Treat the new member as a member at transfer.",
   instructionIf (trade && x.assetKind == .insuranceSubsidiaryStock) "Insurance subsidiary stock is active property.",
   [clause trigger False (.dollars recognized.2),
    clause (trigger ∧ x.businessIncome) False (.rationalDollars (recognized.2*x.recognizedYearApportionmentBP) 10000),
    clause (trigger ∧ x.businessIncome) x.modifiedSalesBy25137 (.instruction "Treat the sale as occurring in the recognition year.")],
   balanceIf trigger e.stockBasisAdjustment24425,
   [clause (defer ∧ early.isSome) False (.instruction s!"Accelerated into first failure year {recognized.1}."),
    clause (defer ∧ notified.isSome) False (.date (notified.getD x.transferred)),
    clause (defer ∧ e.firstUnreportedYear.isSome ∧ notified.isNone) False
      (.review "Verify when ownership reporting was completed to date the four-year assessment rule.")],
   instructionIf (trade && frozenExclusion x) "The January 2015 property exclusion prevents active-business deferral.",
   amountIf (trade && x.applicablePartnershipShareBP.isSome) (initialInsurerGain x),
   instructionIf split "Treat the §355 or related §356 distribution as an exchange.",
   instructionIf (effect && spinDistribution x.event && x.fromInsurer) "Insurer distributor excluded from subdivision (f).",
   instructionIf (effect && spinDistribution x.event && !x.toInsurer) "Noninsurer recipient excluded from subdivision (f).",
   amountIf (effect && contributionToInsurer x) x.market,amountIf split recognized.2,
   instructionIf liq "Apply the special §332 liquidation rules.",
   instructionIf (liq && x.toInsurer) "Disapply §337(a) and (b)(1) for the 80% distributee.",
   amountIf (liq && x.fromInsurer) (dividendFromLiquidation x),
   insurerDividendAllowance (liq && x.fromInsurer) (dividendFromLiquidation x-x.liquidationOverlap24455)
     x.liquidatingParentDeduction,
   instructionIf effect "Apply the statutory group definitions.",
   instructionIf (x.fromInsurer || x.toInsurer) "Constitutional insurer including out-of-state companies.",
   instructionIf effect "Apply §25105.",instructionIf effect "Combined group under §§25101 and 25110.",
   amountIf effect x.regulatoryDuplicateAmount,
   instructionIf (ready && grantedInsurerRelief x) "Apply granted relief after the required showing or tribunal finding.",
   [clause (ready ∧ inForce24465 x) False (.date x.transferred),
    clause x.finalApprovalBeforeJune232004 False (.instruction "Treat as entered before June 23, 2004.")]]

inductive InsurerQuestion where
  | deemed24455 (x : CaptiveGroupYear)
  | transfer24465 (x : InsurerTransaction)
  deriving Repr, FromJson, ToJson
def insurerPlan : InsurerQuestion → Plan Effect
  | .deemed24455 x => ⟨"24455",captiveRows x⟩
  | .transfer24465 x => ⟨"24465",transferRows24465 x⟩
abbrev stateInsurerRule := readPlan insurerPlan
theorem stateInsurer_cases (k : String) (q : InsurerQuestion) (v : Judgments Effect) :
    resolve (stateInsurerRule k) q = some v ↔ permits (stateInsurerRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
