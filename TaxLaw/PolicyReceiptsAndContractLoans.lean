import TaxLaw.TaxableLifeAndTermPayments

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
inductive ContractKind72
  | annuity | ordinaryLife | mec
  | qualifiedTrust | qualifiedTrustContract | annuity403a | annuity403b
  | lifeEmployee818 | ira | esopDividend | tuition529 | education530
  deriving Repr, BEq, ToJson, FromJson

inductive Event72
  | payment | dividend | dischargingRefund | completeTermination | loan | pledge
  | gift | qualifyingRiderCharge
  deriving Repr, BEq, ToJson, FromJson

structure PolicyProceeds where
  kind : ContractKind72
  event : Event72
  amount : Nat
  premiums : Nat
  priorExcluded : Nat
  cashBeforeCharges : Nat
  cashSurrenderValue : Nat
  otherCostSameIssuerHolderYear : Nat := 0
  otherValueSameIssuerHolderYear : Nat := 0
  accountValue : Nat := 0
  forfeitable : Nat := 0
  employeeCostDecember1986UnderWithdrawablePlan : Nat := 0
  paidSince1986 : Nat := 0
  heldByIndividual : Bool := true
  afterStart : Bool := false
  preAugust14Investment : Bool := false
  retainedAsPremium : Nat := 0
  regulationEarningsFirst : Bool := false
  section1041 : Bool := false
  solelyForListedBurialExpenses : Bool := false
  maximumDeathBenefit : Nat := 0
  otherProvisionControls : Bool := false
  deriving Repr, ToJson, FromJson

def issuerPool72 (q : PolicyProceeds) := q.kind == .mec || q.kind == .annuity
def policyCost (q : PolicyProceeds) :=
  if q.kind == .esopDividend then 0 else
    q.premiums - q.priorExcluded + if issuerPool72 q then q.otherCostSameIssuerHolderYear else 0
def policyCash (q : PolicyProceeds) :=
  q.cashBeforeCharges + if issuerPool72 q then q.otherValueSameIssuerHolderYear else 0
def planContract72 (k : ContractKind72) :=
  [ContractKind72.qualifiedTrust, .qualifiedTrustContract, .annuity403a, .annuity403b,
    .lifeEmployee818, .ira, .esopDividend].contains k
def burialPledge (q : PolicyProceeds) :=
  q.kind == .mec && q.event == .pledge && q.solelyForListedBurialExpenses && q.maximumDeathBenefit ≤ 25000
def fullPayment72 (q : PolicyProceeds) :=
  q.event == .completeTermination || q.event == .dischargingRefund
def afterContractStarts (q : PolicyProceeds) := q.afterStart && !fullPayment72 q
def educationPolicy (q : PolicyProceeds) := q.kind == .education530 || q.kind == .tuition529
def proRata72 (q : PolicyProceeds) := (planContract72 q.kind && !q.afterStart) || educationPolicy q
def investmentFirst (q : PolicyProceeds) :=
  !proRata72 q && (fullPayment72 q || q.preAugust14Investment ||
    (q.kind == .ordinaryLife && !q.regulationEarningsFirst) || planContract72 q.kind)
def protectedEmployeeCost (q : PolicyProceeds) :=
  if planContract72 q.kind then min q.amount (min (policyCost q)
    (q.employeeCostDecember1986UnderWithdrawablePlan-q.paidSince1986)) else 0
def borrowingUnderContract (q : PolicyProceeds) := q.event == .loan || q.event == .pledge
def policyAmount (q : PolicyProceeds) :=
  if q.event == .gift then
    if q.section1041 then 0 else q.cashSurrenderValue - policyCost q
  else if borrowingUnderContract q && (investmentFirst q || burialPledge q ||
    (!q.heldByIndividual && q.kind != .mec)) then 0
  else q.amount

structure NonperiodicAllocation where
  included : Nat
  excluded : Nat
  endingInvestment : Nat
  deriving Repr, ToJson, DecidableEq

def contractAllocation (q : PolicyProceeds) : Option NonperiodicAllocation := do
  guard (!q.otherProvisionControls && (q.event != .gift || (q.kind == .annuity && q.heldByIndividual)) &&
    (!borrowingUnderContract q || (!planContract72 q.kind && !educationPolicy q)))
  let cost := policyCost q
  let paid := policyAmount q
  if q.event == .qualifyingRiderCharge then
    guard (issuerPool72 q || q.kind == .ordinaryLife)
    return ⟨0,paid,cost-paid⟩
  if q.event == .gift then return ⟨paid,0,cost+paid⟩
  let free ←
    if proRata72 q then do
      let grandfathered := protectedEmployeeCost q
      let balance := q.accountValue - q.forfeitable - grandfathered
      if paid == grandfathered || cost == grandfathered then pure grandfathered
      else do
        guard (paid-grandfathered ≤ balance)
        let share ← Pension.ratioExclusion (paid-grandfathered) (cost-grandfathered)
          balance (cost-grandfathered)
        pure (grandfathered+share)
    else if afterContractStarts q then pure 0
    else if investmentFirst q then pure (min cost paid)
    else pure (paid-(policyCash q-cost))
  let retained := if q.event == .dividend then min paid q.retainedAsPremium else 0
  let exclusion := if !afterContractStarts q && !investmentFirst q then retained else 0
  let taxable := paid-free-exclusion
  let next := if borrowingUnderContract q then cost+taxable else cost+retained-(paid-taxable)
  return ⟨taxable,paid-taxable,next⟩

def policyReceiptRows (q : PolicyProceeds) : List Finding :=
  let result := contractAllocation q
  let included := result.map (·.included)
  let recovered := result.map (·.excluded)
  let ending := result.map (·.endingInvestment)
  let a := policyAmount q
  let cost := policyCost q
  let cash := policyCash q
  let plan := planContract72 q.kind
  let school := educationPolicy q
  let mec := q.kind == .mec
  let div := q.event == .dividend
  let gift := q.event == .gift && !q.section1041
  let deemed := borrowingUnderContract q && a > 0 && result.isSome
  let ltc := q.event == .qualifyingRiderCharge && result.isSome
  let full := fullPayment72 q
  let active := !ltc && !q.otherProvisionControls
  let proportional := proRata72 q
  let after := active && afterContractStarts q && !proportional
  let basisFirst := active && investmentFirst q
  let alloc := active && !after && !basisFirst
  let earningsFirst := alloc && !proportional
  [instructionIf true "Apply section 72(e) to receipts subject to this residual rule.",
   instructionIf true "The contract is an annuity, endowment, or life policy, or is specially designated by statute.",
   amountIf true a,
   reviewIf q.otherProvisionControls "Apply the other subtitle provision governing this payment.",
   instructionIf div "Treat a contract dividend as nonperiodic.",
   amountIf active a,
   optionalAmount (if after then included else none),
   instructionIf alloc "Allocate between income and investment.",
   optionalAmount (if alloc then included else none),
   optionalAmount (if alloc then recovered else none),
   instructionIf earningsFirst "Allocate earnings first.",
   amountIf earningsFirst (min a (cash-cost)),
   amountIf earningsFirst cash ++ instructionIf earningsFirst "Disregard surrender charges.",
   amountIf earningsFirst cost,
   amountIf earningsFirst (a-(cash-cost)),
   instructionIf deemed "Treat as received for income allocation.",
   instructionIf (deemed && q.heldByIndividual) "Apply to individual holder.",
   amountIf (deemed && q.event == .loan) a,
   amountIf (deemed && q.event == .pledge) a,
   optionalAmount (if deemed then ending else none) ++ instructionIf deemed "Add the taxed amount to investment. A deemed payment does not itself consume basis.",
   amountIf (alloc && div) (min a q.retainedAsPremium),
   instructionIf gift "Charge the transferor with the excess on a below-value transfer.",
   amountIf gift q.cashSurrenderValue,
   amountIf gift cost,
   amountIf gift a,
   instructionIf (q.event == .gift && q.section1041) "Exempt the interspousal or divorce transfer.",
   optionalAmount (if gift then ending else none),
   instructionIf basisFirst "Use section 72(e)(5).",
   instructionIf basisFirst "Displace earnings-first and the loan-or-pledge rule.",
   instructionIf (basisFirst && !after) "Apply investment-first recovery.",
   optionalAmount (if basisFirst && !after then included else none),
   instructionIf q.preAugust14Investment "Separate later contributions and grandfather only investment before August 14, 1982.",
   instructionIf (q.kind == .ordinaryLife && !q.regulationEarningsFirst) "Recover investment first under the ordinary life or endowment policy.",
   instructionIf plan "Apply the designated retirement-plan rule subject to proportional recovery.",
   instructionIf (q.kind == .qualifiedTrust) "Include exempt section 401(a) trust.",
   instructionIf plan "Classify a plan contract by purchase and plan.",
   instructionIf (q.kind == .qualifiedTrustContract) "Include an exempt trust's purchased contract.",
   instructionIf (q.kind == .annuity403a) "Include 403(a) purchases.",
   instructionIf (q.kind == .annuity403b) "Include 403(b) contracts.",
   instructionIf (q.kind == .lifeEmployee818) "Include 818(a)(3) life insurer employee contracts.",
   instructionIf (q.kind == .ira) "Use the individual retirement account or annuity pool under section 408.",
   instructionIf (q.kind == .esopDividend) "Section 404(k) dividends form a separate trust-purchased contract.",
   instructionIf full "Apply special full-discharge treatment.",
   instructionIf (q.event == .dischargingRefund) "Refund in one or more sums fully discharges the contract.",
   instructionIf (q.event == .completeTermination) "Complete surrender, redemption, or maturity.",
   instructionIf full "Do not tax the full payment merely because the annuity started.",
   amountIf true cost,
   amountIf true q.premiums,
   amountIf true q.priorExcluded,
   instructionIf false "Repealed.",
   instructionIf (plan && !q.afterStart) "Restore allocation for distributions before the annuity starting date.",
   optionalAmount (if proportional then recovered else none) ++ reviewIf (proportional && result.isNone) "Supply vested balance measured at the prescribed valuation time.",
   amountIf (plan && proportional) (q.accountValue-q.forfeitable),
   amountIf (plan && proportional) (protectedEmployeeCost q),
   instructionIf school "Apply proportional investment to tuition or Coverdell proceeds before exclusions elsewhere in the Code.",
   instructionIf mec "Use the modified-endowment rules in place of the ordinary life policy rule.",
   instructionIf mec "Apply earnings-first allocation and the borrowing or pledge rule.",
   instructionIf (mec && deemed) "Include nonindividual holders.",
   instructionIf (burialPledge q) "Carve out a pledge solely for section 7702(e)(2)(C)(iii) expenses up to the maximum death benefit threshold.",
   instructionIf ltc "Give a qualifying long-term-care rider charge priority.",
   optionalAmount (if ltc then ending else none),
   amountIf ltc 0,
   instructionIf (mec || q.kind == .annuity) "Aggregate contracts for income measurement.",
   amountIf mec cash ++ instructionIf mec "Pool modified endowments by issuing company, policyholder, and calendar year.",
   amountIf (q.kind == .annuity) cash ++ instructionIf (q.kind == .annuity) "Pool annuities by issuing company, policyholder, and calendar year.",
   instructionIf plan "Omit retirement contracts from these issuer pools.",
   instructionIf true "Treasury may regulate serial purchases or other avoidance."]

def smallBurialPledge (benefit : Nat) : PolicyProceeds :=
  {kind := .mec, event := .pledge, amount := 10000, premiums := 15000, priorExcluded := 0,
   cashBeforeCharges := 21000, cashSurrenderValue := 19500, maximumDeathBenefit := benefit,
   solelyForListedBurialExpenses := true}

theorem burial_policy_boundary_controls_inclusion_and_basis :
    contractAllocation (smallBurialPledge 25000) = some ⟨0,0,15000⟩ ∧
    contractAllocation (smallBurialPledge 25001) = some ⟨6000,4000,21000⟩ ∧
    contractAllocation {smallBurialPledge 25001 with event := .qualifyingRiderCharge}
      = some ⟨0,10000,5000⟩ := by decide +kernel
end TaxLaw.CorporateEarningsLaw
