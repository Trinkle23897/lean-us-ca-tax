import TaxLaw.HomeAndDisasterWithdrawals
import TaxLaw.TransferWindow

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California Retirement

inductive ReceivingPlan
  | ira | individualAnnuity | trust | annuityPlan | government | shelteredContract
  deriving Repr, ToJson, FromJson, BEq

structure EmployeeRollover where
  move : Transfer
  destination : ReceivingPlan
  separateAccounting : Bool := false
  pretaxEligible : Nat
  designatedRothSource : Bool := false
  destinationRoth : Bool := false
  samePlanRothProgram : Bool := false
  survivingSpouse : Bool := false
  nonspouseBeneficiary : Bool := false
  designatedInheritedAccount : Bool := false
  terminationOffset : Bool := false
  severanceOffset : Bool := false
  offsetLoan : Option ParticipantBorrowing := none
  daysSuspended : Nat := 0
  releasedAfterQualifyingFreeze : Option Date := none
  samePropertyOrQualifyingProceeds : Bool := true
  distributedPropertyValue : Nat := 0
  saleProceeds : Option Nat := none
  inadvertentOverpayment : Nat := 0
  otherwiseEligibleOverpayment : Bool := false
  recoverySought : Nat := 0
  returnedToPlan : Nat := 0
  disasterHome : Option UncompletedHomePurchase := none
  deriving Repr, FromJson, ToJson

def destinationIndividual (r : EmployeeRollover) :=
  r.destination == .ira || r.destination == .individualAnnuity

def sendAfterTaxFunds (r : EmployeeRollover) :=
  destinationIndividual r || (r.move.direct && r.separateAccounting &&
    (r.destination == .trust || r.destination == .shelteredContract))

def qualifiedOffset (r : EmployeeRollover) :=
  (r.terminationOffset || r.severanceOffset) &&
    r.offsetLoan.any (fun loan => loan.advance > 0 && exemptBorrowing72 loan == some loan.advance)

def rolloverDue (r : EmployeeRollover) :=
  let t := r.move
  if qualifiedOffset r && t.qualifiedLoanOffsetReturnDeadline.isSome then lastDay t
  else match r.releasedAfterQualifyingFreeze with
  | none => Statute.plusDays 60 t.received
  | some thaw =>
    let delayed := Statute.plusDays (60+r.daysSuspended) t.received
    let grace := Statute.plusDays 10 thaw
    if delayed.stamp > grace.stamp then delayed else grace

/-- Eligible value includes appreciation in sale proceeds; pretaxEligible includes its taxable part. -/
def candidateForTransfer (r : EmployeeRollover) :=
  let t := r.move
  let original := qualifiedTransfer t
  if original == 0 then 0 else original+(r.saleProceeds.getD 0-r.distributedPropertyValue)

def transferFromEmployer (r : EmployeeRollover) : Option Nat := do
  let t := r.move
  let ira := destinationIndividual r
  guard (t.origin != .traditional && t.received.valid2025 && t.redeposited.valid &&
    t.received.stamp ≤ t.redeposited.stamp && t.requiredPart ≤ t.gross && t.toIRA == ira &&
    t.qualifiedLoanOffsetReturnDeadline.all (fun d => qualifiedOffset r && d.valid) &&
    r.releasedAfterQualifyingFreeze.all (fun d => d.valid && r.daysSuspended > 0 &&
      t.received.stamp ≤ d.stamp))
  if !r.samePropertyOrQualifyingProceeds || (r.designatedRothSource && !r.destinationRoth) ||
    (r.destinationRoth && !r.designatedRothSource && !ira && !r.samePlanRothProgram) ||
    (r.destination == .government && !r.separateAccounting) ||
    (r.nonspouseBeneficiary && !(t.direct && ira && r.designatedInheritedAccount)) ||
    (!t.direct && !t.waivedSixty && (rolloverDue r).stamp < t.redeposited.stamp) then return 0
  let amount := min t.deposited (candidateForTransfer r)
  return if sendAfterTaxFunds r then amount else min amount r.pretaxEligible

def taxDeferredOnTransfer (r : EmployeeRollover) :=
  if r.destinationRoth && !r.designatedRothSource then 0
  else min r.pretaxEligible ((transferFromEmployer r).getD 0)

def hardshipToBuyHome (r : EmployeeRollover) : Option Nat := do
  let h ← r.disasterHome
  guard (r.move.hardship && r.move.received.valid && h.otherwiseQualified &&
    h.eligibleBeneficiaryAndRollover && h.redeposit.valid && r.move.received.stamp ≤ h.redeposit.stamp &&
    h.previousRedeposits+h.returned ≤ r.move.gross && disasterHomeRedeposit r.move.received h)
  return h.returned

structure FromEmployeeTrust where
  qualifiedExempt : Bool
  foreignOnlyBar : Bool := false
  failsCoverage : Bool := false
  coverageOnlyBar : Bool := false
  currentHCE : Bool := false
  pastHCE : Bool := false
  taxableDistributed72 : Nat
  vestedContributionSection83 : Nat := 0
  nonexemptDistributedOrAvailable : Nat := 0
  nonexemptEarningsBeforeStart : Nat := 0
  fullyVestedAccruedYearEnd : Nat := 0
  investment : Nat := 0
  toPlan : EmployeeRollover
  deriving Repr, ToJson, FromJson

def employerRolloverRows (x : FromEmployeeTrust) : List Finding :=
  let rule := instructionIf true
  let r := x.toPlan
  let t := r.move
  let exempt := x.qualifiedExempt || x.foreignOnlyBar
  let override := !exempt && (x.failsCoverage || x.coverageOnlyBar) && x.currentHCE
  let protectedWorker := !exempt && x.coverageOnlyBar && !x.currentHCE && !x.pastHCE
  let ordinary := !exempt && !override && !protectedWorker
  let dest := r.destination
  let ira := destinationIndividual r
  let move := if exempt then transferFromEmployer r else none
  let eligible := candidateForTransfer r
  let deferredTaxable := taxDeferredOnTransfer r
  let acceptBasis := sendAfterTaxFunds r
  let offset := qualifiedOffset r
  let rolls := move.getD 0 > 0
  let frozen := r.releasedAfterQualifyingFreeze.isSome
  let sale := r.saleProceeds.isSome
  let beneficiary := rolls && r.nonspouseBeneficiary
  let home := hardshipToBuyHome r
  [amountIf exempt (x.taxableDistributed72-deferredTaxable),
   amountIf ordinary x.vestedContributionSection83,
   amountIf ordinary (x.nonexemptDistributedOrAvailable+x.nonexemptEarningsBeforeStart) ++ instructionIf ordinary "Include trust earnings before commencement without section 72(e)(5).",
   instructionIf (!exempt) "Do not treat the beneficiary as grantor owner.",
   amountIf override (x.fullyVestedAccruedYearEnd-x.investment),
   instructionIf protectedWorker "No acceleration for coverage failure alone.",
   instructionIf protectedWorker "Require non-HCE status for this year.",
   instructionIf protectedWorker "Require the same for every period credited as service.",
   rule "Use section 414(q) to identify highly compensated employees.",
   instructionIf rolls "Satisfy each rollover requirement.",
   amountIf exempt eligible,
   optionalAmount move,
   instructionIf r.samePropertyOrQualifyingProceeds "Transfer the same noncash property, subject to the proceeds rule.",
   amountIf exempt deferredTaxable,
   amountIf exempt (if acceptBasis then eligible else min eligible r.pretaxEligible),
   instructionIf (acceptBasis && !ira) "Use direct transfer to trust or section 403(b) with separate accounting of taxable, nontaxable and earnings amounts.",
   instructionIf ira "May transfer basis to an IRA.",
   amountIf rolls deferredTaxable ++ instructionIf rolls "Use the otherwise taxable portion first.",
   dateIf true (rolloverDue r),
   instructionIf t.waivedSixty "Permit an equitable waiver for matters beyond reasonable control.",
   optionalDate t.qualifiedLoanOffsetReturnDeadline ++ instructionIf offset "Use the return deadline including extensions for the offset year.",
   instructionIf offset "Require offset solely from termination or severance-related repayment failure.",
   instructionIf r.terminationOffset "Plan termination caused the offset.",
   instructionIf r.severanceOffset "Severance caused failure under repayment terms.",
   amountIf offset t.gross ++ instructionIf offset "Use the accrued benefit reduction satisfying the loan.",
   instructionIf offset "Check section 72(p)(2) on the underlying borrowing.",
   instructionIf offset "Use section 72(p) qualified employer plans.",
   amountIf true eligible,
   instructionIf t.substantiallyEqualAtLeastAnnual "Test recurring payments at least annually.",
   instructionIf (t.substantiallyEqualAtLeastAnnual && t.lifeOrJoint) "Exclude lifetime and joint life or expectancy payments.",
   instructionIf (t.substantiallyEqualAtLeastAnnual && t.term ≥ 10) "Exclude series lasting at least ten years.",
   amountIf true t.requiredPart,
   instructionIf t.hardship "Exclude employee hardship distributions.",
   rule "Disregard suspended 2020 mandatory payments for direct election, withholding and notice duties.",
   instructionIf (rolls && ira) "Treat as an IRA rollover contribution.",
   rule "Apply the property rules.",
   rule "Accept transferred cash equal to sale proceeds.",
   amountIf sale (r.saleProceeds.getD 0-r.distributedPropertyValue),
   instructionIf sale "Classify cash and other property.",
   amountIf sale (eligible-r.pretaxEligible),
   optionalAmount (if sale then move else none),
   instructionIf sale "Allocate ratably absent irrevocable designation by the extended filing deadline.",
   instructionIf (sale && rolls) "Defer recognition of sale gain or loss to the extent of proceeds rolled.",
   instructionIf frozen "Extend the transfer period.",
   countIf frozen r.daysSuspended,
   dateIf frozen (rolloverDue r),
   instructionIf frozen "Require inability to withdraw.",
   instructionIf frozen "Include financial institution bankruptcy or insolvency.",
   instructionIf frozen "Include state restrictions triggered by actual or threatened failure of financial institutions.",
   instructionIf frozen "Require at least one frozen day in the ordinary sixty-day period.",
   rule "Apply source and destination definitions.",
   instructionIf exempt "Require an exempt section 401(a) trust or special treated-equivalent plan.",
   rule "Identify the receiving plan.",
   instructionIf (dest == .ira) "Section 408(a) account.",
   instructionIf (dest == .individualAnnuity) "Section 408(b) annuity apart from endowments.",
   instructionIf (dest == .trust) "Qualified trust.",
   instructionIf (dest == .annuityPlan) "Section 403(a) plan.",
   instructionIf (dest == .government) "Eligible governmental section 457(b) plan.",
   instructionIf (dest == .shelteredContract) "Section 403(b) contract.",
   instructionIf r.designatedRothSource "Route designated Roth amounts only to designated Roth or Roth IRA.",
   instructionIf r.survivingSpouse "Apply employee rules to surviving spouse.",
   instructionIf (dest == .government && !r.separateAccounting) "Require separate accounting by the receiving governmental plan.",
   instructionIf beneficiary "Use a direct transfer from the decedent's qualified plan to an inherited IRA established for the nonspouse designated beneficiary.",
   optionalAmount (if beneficiary then move else none),
   instructionIf beneficiary "Treat receiving IRA as inherited.",
   instructionIf beneficiary "Apply section 401(a)(9)(B) without clause (iv).",
   rule "Apply look-through beneficiary trust rules as prescribed.",
   instructionIf (r.inadvertentOverpayment > 0) "Classify transferred section 414(aa)(1) overpayments.",
   amountIf (r.otherwiseEligibleOverpayment) (r.inadvertentOverpayment-r.recoverySought),
   amountIf (r.recoverySought > 0) (min r.recoverySought r.returnedToPlan) ++ instructionIf (r.recoverySought > 0) "Treat returned funds as a permitted rollover back.",
   optionalAmount home,
   instructionIf home.isSome "Deem a timely trustee transfer as under section 72(t)(11)(C).",
   instructionIf home.isSome "Require a qualifying hardship payment.",
   instructionIf home.isSome "Include listed section 401(k) and 403(b) hardship sources.",
   instructionIf home.isSome "Require disaster prevention of an affected principal-home purchase or construction.",
   instructionIf home.isSome "Count a payment from 180 days before the incident through 30 days after its end.",
   instructionIf home.isSome "Apply the cross-referenced disaster definitions.",
   instructionIf home.isSome "Use section 72(t)(11) incident, disaster and area.",
   instructionIf home.isSome "Use the repayment period in section 72(t)(8)(F).",
   instructionIf x.foreignOnlyBar "Treat trust as exempt for distributions, nonexemption and rollover rules where foreign organization is the sole impediment."]

def employerSplitBasis (direct : Bool) : EmployeeRollover :=
  {move := {
     origin := .employee, toIRA := false, direct := direct, gross := 10000, deposited := 9000,
     received := ⟨2025,6,1⟩, redeposited := ⟨2025,7,20⟩}
   destination := .shelteredContract, separateAccounting := true, pretaxEligible := 7500}

theorem transfer_method_controls_after_tax_portion :
    transferFromEmployer (employerSplitBasis true) = some 9000 ∧
    transferFromEmployer (employerSplitBasis false) = some 7500 ∧
    taxDeferredOnTransfer (employerSplitBasis true) = 7500 ∧
    taxDeferredOnTransfer {employerSplitBasis true with destinationRoth := true} = 0 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
