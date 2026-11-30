import TaxLaw.FormAndDisqualificationOfIRA
import TaxLaw.TransferWindow
import TaxLaw.RetirementContributionLimit

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California Retirement

structure IRARefund where
  returned : Nat := 0
  day : Date := ⟨2025,9,1⟩
  extendedDeadline : Date := ⟨2026,4,15⟩
  netIncome : Int := 0
  includesNetIncome : Bool := false
  noDeductionOnReturned : Bool := false
  age : Nat := 40
  totalDeposits : Nat := 0
  allowableIgnoringPhaseout : Nat := 0
  employerSEP : Nat := 0
  erroneousRolloverAmount : Nat := 0
  deriving Repr, FromJson, ToJson

def lateReturnLimit (c : IRARefund) :=
  ordinaryDepositLimit c.age + min c.employerSEP 70000 + c.erroneousRolloverAmount

def exemptLateReturn (c : IRARefund) :=
  if c.noDeductionOnReturned && c.totalDeposits ≤ lateReturnLimit c && c.day.valid &&
    c.extendedDeadline.valid && c.extendedDeadline.stamp < c.day.stamp then
    min c.returned (c.totalDeposits-c.allowableIgnoringPhaseout) else 0

structure IRATransferYear where
  transfer : Transfer
  destinationEligible : Bool := true
  extendedFrozenDeadline : Option Date := none
  acquiredAtDeath : Bool := false
  survivingSpouse : Bool := false
  simpleInFirstTwoYears : Bool := false
  toAnotherSimple : Bool := false
  protectedReplacementRollover : Bool := false
  separateOtherDistributions : Nat := 0
  basis : Basis
  refund : IRARefund := {}
  divorceTransfer : Bool := false
  earlySarSepPayment : Nat := 0
  person : Adjustment.Person
  forgoneDeduction : Nat := 0
  electedDifficultyCare : Nat := 0
  pastNondeductible : Nat := 0
  pastRecoveries : Nat := 0
  deriving Repr, FromJson, ToJson

def pretaxAvailableToPlan (x : IRATransferYear) :=
  x.basis.december31IncludingOutstandingRollovers.sum+x.transfer.gross+x.separateOtherDistributions-
    x.basis.nondeductibleByYearEndUS

def iraToEligibleAccount (x : IRATransferYear) : Option Nat := do
  let t := x.transfer
  guard (t.origin == .traditional && t.received.valid2025 && t.redeposited.valid &&
    t.received.stamp ≤ t.redeposited.stamp && t.requiredPart ≤ t.gross && t.deposited ≤ t.gross &&
    t.qualifiedLoanOffsetReturnDeadline.isNone &&
    t.previousIndirectIRAReceipt.all (fun d => d.valid && d.stamp ≤ t.received.stamp))
  if !x.destinationEligible || (x.acquiredAtDeath && !x.survivingSpouse) ||
    (x.simpleInFirstTwoYears && !x.toAnotherSimple && !x.protectedReplacementRollover) then return 0
  let frozen := x.extendedFrozenDeadline.any (fun d => d.valid && t.redeposited.stamp ≤ d.stamp)
  let eligible := deferred {t with waivedSixty := t.waivedSixty || frozen}
  return if t.toIRA then eligible else min eligible (pretaxAvailableToPlan x)

def remainingIRAIncome (ca : Bool) (x : IRATransferYear) : Option Retirement.Recovery := do
  let amount ← iraToEligibleAccount x
  return account x.basis (x.transfer.gross-amount+x.separateOtherDistributions) ca

def difficultyOfCareRoom (q : IRATransferYear) :=
  min (ordinaryDepositLimit q.person.age-q.person.compensation) q.electedDifficultyCare

def nondeductibleLimit (q : IRATransferYear) :=
  let c := Adjustment.ira q.person
  c.atBothIRAs-c.afterWorkPlanTest+min q.forgoneDeduction c.afterWorkPlanTest+difficultyOfCareRoom q

def individualTransferRows (x : IRATransferYear) : List Finding :=
  let rule := instructionIf true
  let c := x.refund
  let t := x.transfer
  let move := iraToEligibleAccount x
  let rolls := move.getD 0 > 0
  let valid := move.isSome
  let annual := t.gross-move.getD 0+x.separateOtherDistributions
  let close := x.basis.december31IncludingOutstandingRollovers.sum
  let out := account x.basis annual false
  let balance := qualifiedTransfer t
  let pretax := pretaxAvailableToPlan x
  let employer := !t.toIRA
  let inherited := x.acquiredAtDeath && !x.survivingSpouse
  let paid := c.returned > 0 && c.noDeductionOnReturned && c.day.valid && c.extendedDeadline.valid
  let timely := paid && c.day.stamp ≤ c.extendedDeadline.stamp && c.includesNetIncome
  let late := paid && c.day.stamp > c.extendedDeadline.stamp
  [amountIf valid out.taxable,
   rule "Aggregate for section 72 subject to Roth and other special rules.",
   rule "Treat all owner IRAs of the same class as one contract.",
   amountIf valid annual,
   amountIf valid close,
   amountIf valid (close+annual),
   optionalAmount move,
   instructionIf rolls "Exclude qualifying rollover dollars.",
   dateIf t.toIRA (lastDay t) ++ instructionIf t.toIRA "Deposit in an IRA for the same person.",
   amountIf employer (min pretax balance) ++ instructionIf employer "Cap employer plan rollovers at taxable value.",
   instructionIf employer "Use plans under clauses (iii) through (vi) of 402(c)(8)(B).",
   instructionIf (t.toIRA && !twelveSeparate t) "Deny a second indirect IRA rollover within the prior year.",
   instructionIf inherited "Apply inherited account restrictions.",
   instructionIf inherited "Reject a tax-free rollover from or into this inherited account.",
   instructionIf inherited "Keep this account out of tests for other rollovers.",
   instructionIf inherited "Require both inheritance conditions.",
   instructionIf x.acquiredAtDeath "Acquired due to death of another person.",
   instructionIf inherited "Recipient is other than the surviving spouse.",
   amountIf rolls (move.getD 0) ++ instructionIf rolls "Exclude only the portion deposited within the permitted period.",
   instructionIf rolls "Apply eligible destinations specified in 408(d)(3)(A).",
   amountIf true t.requiredPart ++ instructionIf (t.requiredPart > 0) "Exclude required distributions from rollover.",
   optionalDate x.extendedFrozenDeadline,
   instructionIf (x.simpleInFirstTwoYears && !x.toAnotherSimple && !x.protectedReplacementRollover) "Limit early SIMPLE rollovers to another SIMPLE absent the replacement-plan exception.",
   instructionIf (rolls && employer) "Apply special investment accounting.",
   amountIf (rolls && employer) t.gross,
   amountIf (rolls && employer) (move.getD 0),
   instructionIf (rolls && employer) "Override ordinary pooling for the rolled portion.",
   instructionIf (rolls && employer) "Allocate section 72 in stages.",
   instructionIf (rolls && employer) "Account separately for the plan transfer.",
   amountIf (rolls && employer) pretax ++ instructionIf (rolls && employer) "Allocate the rolled portion first to aggregate income.",
   amountIf (rolls && employer) out.carryProrated,
   instructionIf t.waivedSixty "Recognize equitable waiver for hardship including casualty, disaster or matters beyond control.",
   amountIf timely c.returned,
   dateIf timely c.extendedDeadline,
   instructionIf timely "Deny a section 219 deduction for returned amounts.",
   instructionIf timely "Distribute attributable net income.",
   balanceIf timely c.netIncome ++ instructionIf timely "Attribute net income to the contribution year.",
   amountIf late (lateReturnLimit c),
   instructionIf late "Use the late correction rule after the filing deadline including extensions.",
   amountIf late (exemptLateReturn c),
   amountIf (c.employerSEP > 0) (min c.employerSEP 70000),
   instructionIf (c.erroneousRolloverAmount > 0) "Raise the late correction cap for specified mistaken rollovers.",
   rule "Require reasonable reliance on a subtitle F information return.",
   rule "Require erroneous information.",
   amountIf true c.erroneousRolloverAmount,
   rule "Compute the allowance before the 219(g) phaseout.",
   instructionIf x.divorceTransfer "Transfer to a spouse or former spouse under the applicable instrument without realization. The recipient owns the transferred interest thereafter.",
   shareIf (x.earlySarSepPayment > 0) x.earlySarSepPayment 10 ++ amountIf (x.earlySarSepPayment > 0) x.earlySarSepPayment ++ instructionIf (x.earlySarSepPayment > 0) "Tax premature deferral payments and earnings before the discrimination determination despite ordinary exceptions.",
   rule "Count section 402(h) and (k) exclusions as section 219 deductions for returned amounts and section 4973."]

def individualBasisRows (q : IRATransferYear) : List Finding :=
  let rule := instructionIf true
  let cap := nondeductibleLimit q
  let elected := q.person.contribution.nondeductibleDesignated
  let amount := q.transfer.gross+q.separateOtherDistributions
  let c := Adjustment.ira q.person
  let report := elected > 0 || amount > 0 || q.pastNondeductible > 0
  [rule "Permit designated nondeductible deposits.",
   amountIf true cap,
   rule "Determine the nondeductible ceiling.",
   amountIf true (c.atBothIRAs-c.afterWorkPlanTest),
   amountIf true c.atBothIRAs,
   amountIf true c.afterWorkPlanTest,
   amountIf true (min q.forgoneDeduction c.afterWorkPlanTest),
   amountIf (elected ≤ cap) elected,
   rule "Designate nondeductible dollars on the income tax return.",
   rule "Apply prior-year attribution under section 219(f)(3).",
   instructionIf report "Require additional IRA reporting.",
   amountIf (elected > 0) elected,
   amountIf (amount > 0) amount,
   instructionIf report "Furnish this year and in succeeding years as prescribed.",
   instructionIf report "Report contribution, distribution and basis data.",
   amountIf report elected,
   amountIf report amount,
   amountIf report (q.pastNondeductible-q.pastRecoveries),
   amountIf report q.pastNondeductible,
   amountIf report q.pastRecoveries,
   amountIf report q.basis.december31IncludingOutstandingRollovers.sum,
   instructionIf report "Include further prescribed information.",
   rule "Apply section 6693(b) to reporting of nonexistent contributions.",
   instructionIf (q.electedDifficultyCare > 0) "Elect additional basis deposits for qualifying section 131 difficulty-of-care payments.",
   amountIf true (ordinaryDepositLimit q.person.age),
   amountIf true q.person.compensation,
   amountIf true (difficultyOfCareRoom q)]

def fundingFromIRA (required : Nat) : IRATransferYear :=
  {transfer := {
     origin := .traditional,toIRA := false,direct := false,received := ⟨2025,1,8⟩,
     redeposited := ⟨2025,1,10⟩, gross := 20000, deposited := 20000, requiredPart := required}
   basis := ⟨7000,7000,500,0,[5000]⟩, person := RetirementLaw.nearIRA false}

theorem required_payment_and_pretax_compete_for_rollover_limit :
    iraToEligibleAccount (fundingFromIRA 0) = some 18000 ∧
    iraToEligibleAccount (fundingFromIRA 4000) = some 16000 ∧
    (remainingIRAIncome false (fundingFromIRA 0)).map (·.taxable) = some 0 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
