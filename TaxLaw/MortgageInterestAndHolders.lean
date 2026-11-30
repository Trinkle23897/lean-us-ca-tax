import TaxLaw.CaliforniaFundBase
import TaxLaw.MortgagePools

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Funds EntityIncomeLaw

def mortgageHolderRoute (s : PoolStatus) : List Finding :=
  let elect := conduitHolderTaxation s
  [instructionIf elect "No entity income tax or corporation, partnership or trust status except as specified.",
   instructionIf elect "Tax regular and residual owners under this part."]

def regularMortgageNote (x : Regular) : List Finding :=
  [instructionIf true "Treat as debt.",amountIf true x.accrued,
   amountIf true (converted x) ++ amountIf true (x.dispositionGain-converted x),
   amountIf true x.yield110AFRSinceAcquisition,amountIf true x.incomeActuallyIncludibleSinceAcquisition,
   instructionIf true "Apply §1272(a)(6) discount accrual."]

def residualMortgageNote (q : Stake) : List Finding :=
  let rule := instructionIf true
  let ok := usableStake q
  let r := computeShare q
  [balanceIf ok r.allocated ++ reviewIf (!ok) "Supply a full calendar quarter and check daily interest fractions.",
   rule "Allocate by day.",
   countIf ok q.days,
   ratioIf ok q.sumDailyOwnershipBP (10000*q.days),
   rule "Conduit computation.",
   rule "Apply individual accrual method subject to exceptions.",
   rule "Regular interests debt.",
   rule "Accrue discount under §1276(b)(2) without §§1276(a),1277.",
   rule "Omit prohibited-transaction items.",
   rule "Deny §703(a)(2) except §212.",
   rule "Subtract §860G(c) tax from foreclosure income.",
   amountIf ok (-q.quarterNet).toNat,
   rule "Deductions.",
   rule "Less gross income.",
   rule "Apply income modifications to losses.",
   amountIf ok q.closingDistribution,
   amountIf ok (q.closingDistribution-r.distributionGain),
   amountIf ok r.distributionGain ++ instructionIf (ok && r.distributionGain > 0) "Sale or exchange gain.",
   amountIf ok r.allocated.toNat,
   amountIf ok r.endingBasis,
   amountIf ok q.closingDistribution,
   amountIf ok r.allowedLoss,
   rule "Ordinary character for allocated income and loss.",
   amountIf ok r.allowedLoss,
   amountIf ok r.carriedLoss ++ instructionIf ok "Unused loss incurred next quarter for this holder.",
   amountIf ok r.excessInclusion]

def continuingMortgageElection (x : PoolStatus) : List Finding :=
  let rule := instructionIf true
  let p := adjustedConduit x
  [instructionIf (recognized p) "REMIC.",
   instructionIf p.electionEveryYear "Continuing election.",
   instructionIf p.solelyRegularAndResidual "Only regular and residual interests.",
   instructionIf (p.residualClasses == 1 && p.proRata) "One pro rata residual class.",
   instructionIf p.substantiallyEligibleAssetsFromDeadlineContinuously "Substantially all eligible mortgages or permitted investments after third-month deadline.",
   instructionIf p.calendarYear "Calendar year.",
   instructionIf p.responsibleArrangementsAndInformation "Reasonable arrangements.",
   rule "Prevent disqualified residual owners.",
   rule "Provide §860E information to holders.",
   instructionIf (x.onlyAssetShortfallDuringQualifiedLiquidation && inLiquidation x.windUp) "Disregard asset failure during qualified liquidation.",
   rule "Election for first taxable year continues for all succeeding years.",
   instructionIf (p.ceasedDuringThisOrPriorYear && !recognized p) "Cease treatment for whole year and thereafter.",
   rule "Termination relief.",
   instructionIf p.ceasedDuringThisOrPriorYear "Status lost.",
   instructionIf p.secretaryDeterminedInadvertentAndContinued "Treasury finds inadvertence.",
   instructionIf p.timelyCorrected "Restore promptly within reasonable period.",
   instructionIf p.allAffectedAgree "Entity and affected holders agree to required adjustments.",
   instructionIf (p.ceasedDuringThisOrPriorYear && recognized p) "Continue for specified period."]

structure ResidualOwnerFacts where
  governmentOrInternational : Bool := false
  taxableInstrumentalityException : Bool := false
  exempt : Bool := false
  subject511 : Bool := false
  farmCoop521 : Bool := false
  cooperative1381a2C : Bool := false
  affidavit : Bool := false
  knowsFalse : Bool := false
  deriving Repr, ToJson, FromJson

def disqualifiedOwner (x : ResidualOwnerFacts) :=
  (x.governmentOrInternational && !x.taxableInstrumentalityException) ||
    (x.exempt && !x.subject511 && !x.farmCoop521) || x.cooperative1381a2C

def ownerAffidavitRelief (x : ResidualOwnerFacts) := x.affidavit && !x.knowsFalse

structure ResidualBarrier where
  included860C : Nat
  annualAccruals : Nat
  disregardAccrualsByReg : Bool := false
  issuePrice : Nat := 0
  priorQuarterAccruals : Nat := 0
  priorDistributions : Nat := 0
  daysInQuarter : Nat := 0
  /-- Already at 120 percent adjusted for quarterly compounding and duration. -/
  quarterRateNumerator : Nat := 0
  quarterRateDenominator : Nat := 1
  /-- The aggregate below excludes this residual interest. -/
  others : ExcessIncome := ⟨0,0,0,false⟩
  reit : Bool := false
  reitTaxableLessNetGain : Nat := 0
  shareDividendBP : Nat := 0
  transfer : ResidualOwnerFacts := {}
  record : ResidualOwnerFacts := {}
  presentValueFutureExcess : Nat := 0
  viaAgent : Bool := false
  recordAllocableExcess : Nat := 0
  waived : Bool := false
  correctedWithoutDelay : Bool := false
  requiredPaymentMet : Bool := false
  deriving Repr, ToJson, FromJson

def transferWaived (x : ResidualBarrier) := x.waived && x.correctedWithoutDelay && x.requiredPaymentMet
def exciseOnResidual (s : ResidualOwnerFacts) := disqualifiedOwner s && !ownerAffidavitRelief s
def excessTransferTax (x : ResidualBarrier) :=
  if exciseOnResidual x.transfer && !transferWaived x then regular false x.presentValueFutureExcess else 0
def recordEntityTax (x : ResidualBarrier) :=
  if exciseOnResidual x.record then regular false x.recordAllocableExcess else 0

def residualTaxLimits (x : ResidualBarrier) : List Finding :=
  let rule := instructionIf true
  let relief := ownerAffidavitRelief
  let excess := x.included860C - (if x.disregardAccrualsByReg then 0 else x.annualAccruals)
  let q := {x.others with totalOfExcessInclusions := x.others.totalOfExcessInclusions + excess}
  let r := residualFloor q
  let price := x.issuePrice+x.priorQuarterAccruals-x.priorDistributions
  let residual := q.totalOfExcessInclusions - x.reitTaxableLessNetGain
  let transfer := exciseOnResidual x.transfer && !transferWaived x
  let pass := exciseOnResidual x.record
  [amountIf true r.1,
   rule "Treat consolidating affiliate group as one.",
   rule "Omit excess.",
   rule "Exclude in determining §172 loss.",
   rule "Exclude from absorption taxable income.",
   rule "Minimum tax.",
   rule "Use ordinary taxable income before this floor in §55(b)(1)(D).",
   amountIf true r.2.1,
   rule "Exclude excess in computing alternative NOL deduction.",
   amountIf q.subjectTo511 r.2.2,
   rule "Definitions.",
   amountIf true excess,
   amountIf true x.included860C,
   amountIf true x.annualAccruals,
   instructionIf x.disregardAccrualsByReg "Ignore accrual allowance where residual interests lack significant value.",
   shareIf (x.daysInQuarter > 0 && x.quarterRateDenominator > 0) (price*x.quarterRateNumerator) (x.quarterRateDenominator*x.daysInQuarter),
   amountIf true price,
   rule "Use 120 percent long-term AFR, compounded quarterly and adjusted for quarter length.",
   amountIf true x.issuePrice,
   amountIf true x.priorQuarterAccruals,
   amountIf true x.priorDistributions,
   rule "Use hypothetical §1274(d) debt rate without paragraph (2).",
   instructionIf x.reit "Residual held by REIT.",
   amountIf x.reit residual,
   amountIf x.reit q.totalOfExcessInclusions,
   amountIf x.reit x.reitTaxableLessNetGain,
   shareIf x.reit (residual*x.shareDividendBP) 10000,
   rule "Pass through as holder excess inclusion.",
   rule "Apply similar rules to RICs, common trust funds and subchapter T organizations.",
   instructionIf transfer "Taxable transfer to disqualified organization.",
   amountIf true (excessTransferTax x),
   amountIf transfer x.presentValueFutureExcess,
   ratioIf transfer 21 100,
   instructionIf (transfer && x.viaAgent) "Tax payable by agent." ++ instructionIf (transfer && !x.viaAgent) "Transferor pays.",
   instructionIf (relief x.transfer) "Affidavit exception.",
   instructionIf x.transfer.affidavit "Furnished nondisqualification affidavit.",
   instructionIf (!x.transfer.knowsFalse) "No actual knowledge of falsity at transfer.",
   instructionIf (disqualifiedOwner x.transfer) "Disqualified owner.",
   rule "Government, international organization and agencies.",
   rule "Exempt organizations other than §521 cooperatives unless subject to §511.",
   rule "§1381(a)(2)(C) cooperative.",
   rule "Apply §168(h)(2)(D) taxable-instrumentality exceptions as modified for FHLMC.",
   amountIf true (recordEntityTax x),
   amountIf pass x.recordAllocableExcess,
   ratioIf pass 21 100,
   rule "Pass-through classes.",
   rule "RIC, REIT or common trust.",
   rule "Partnership, trust or estate.",
   rule "Subchapter T.",
   rule "Include nominees absent exception.",
   amountIf pass (x.recordAllocableExcess-recordEntityTax x) ++ instructionIf pass "Tax reduces gross inclusion other than for this subsection.",
   instructionIf (relief x.record) "Affidavit exception.",
   instructionIf x.record.affidavit "Record holder furnishes affidavit.",
   instructionIf (!x.record.knowsFalse) "No actual knowledge throughout period.",
   instructionIf (transferWaived x) "Discretionary waiver granted.",
   instructionIf x.correctedWithoutDelay "End disqualified holding within reasonable time.",
   instructionIf x.requiredPaymentMet "Pay amount required by Secretary.",
   rule "Treat as excise taxes subject to deficiency procedures.",
   rule "No §817 variable contract reserve adjustment to extent of excess absent regulations."]

def interest110Rate : Regular := ⟨3000,9200,8800,1700⟩
def lossOnResidual : Stake := ⟨8000,-100000,90,90000,3000,250,false⟩
def uncertainCertificate (knownFalse : Bool) : ResidualBarrier :=
  let charity : ResidualOwnerFacts := {exempt := true, affidavit := true, knowsFalse := knownFalse}
  { included860C := 30000, annualAccruals := 2000, issuePrice := 40000, daysInQuarter := 90,
    quarterRateNumerator := 125, quarterRateDenominator := 10000, transfer := charity, record := charity,
    presentValueFutureExcess := 50000, recordAllocableExcess := 28000, viaAgent := true }

theorem affidavit_protects_only_without_actual_knowledge :
    excessTransferTax (uncertainCertificate false) = 0 ∧
    excessTransferTax (uncertainCertificate true) = 10500 ∧
    recordEntityTax (uncertainCertificate true) = 5880 := by decide +kernel

theorem residual_distribution_precedes_quarter_loss_limit :
    oneQuarter lossOnResidual = some ⟨-10000,0,5000,5000,0,0⟩ := by decide +kernel
end TaxLaw.CorporateEarningsLaw
