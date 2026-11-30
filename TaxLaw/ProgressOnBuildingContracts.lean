import TaxLaw.IncomeFromStateContracts
import TaxLaw.ProportionalTrustYears

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California

structure ContractComparisonYear where
  reportedCumulative : Int
  undiscountedRecomputedCumulative : Int
  correctedYearLessOriginal : Int
  regularTaxChangeCents : Option Int
  individualMajorityThroughout : Bool
  highestIndividualBP : Nat
  corporateBP : Nat
  overpaymentRatePeriods : List Reciprocal.Span
  deriving Repr, ToJson, FromJson

/-- Amounts for the current PCM portion use separate progress costs and
    deductible costs. Other-method income is already limited to its portion. -/
structure ConstructionProgress where
  contract : Alt.Contract
  earlierContractFactsReviewed : Bool := false
  manufacture : Bool := false
  uniqueNotInventoried : Bool := false
  normalMonths : Nat := 0
  contractPrice : Nat := 0
  totalExpectedCost : Nat := 0
  progressCost : Nat := 0
  taxCostDeductibleToDate : Nat := 0
  recognizedPCMNetBefore : Int := 0
  otherMethodCurrent : Int := 0
  electFullPCM : Bool := false
  tenPercentMethod : Bool := false
  thresholdYearAlreadyReached : Bool := false
  simplifiedCosts : Bool := false
  yearAfterCompletion : Bool := false
  unreportedRemaining : Nat := 0
  commencement : Option Date := none
  accrual : Bool := true
  fivePercentDate : Option Date := none
  completion : Option Date := none
  usContract : Bool := false
  costPlus : Bool := false
  identifiedAdditionalCosts : Nat := 0
  completionOrAdjustmentYear : Bool := false
  completedWithinTwoYears : Bool := false
  totalAnnualizedReceipts : Nat := 0
  receiptsYears : Nat := 0
  passThrough : Bool := false
  peakFiveBP : Nat := 0
  substantiallyAllUS : Bool := false
  tenPercentLookbackElection : Bool := false
  postCompletion : Bool := false
  actualCumulative : Int := 0
  lastLookbackCumulative : Int := 0
  priorYears : List ContractComparisonYear := []
  computationAndPeriodsVerified : Bool := false
  deriving Repr, ToJson, FromJson

def constructionMethod460 (ca : Bool) (x : ConstructionProgress) : Option Alt.Selected := do
  let c := x.contract
  if x.manufacture then
    let long := !c.completedInEntryYear && (x.uniqueNotInventoried || x.normalMonths > 12)
    return ⟨long,false,false,if long then 100 else 0,long,false,false⟩
  guard (Alt.validContract c || (x.earlierContractFactsReviewed && c.firstDayOfTaxYear.year < 2025))
  return if ca then Accounts.inState c else Alt.requiredMethod c

def constructionInterestStart (x : ConstructionProgress) : Option Date := do
  let t ← x.commencement
  if !x.accrual then return t
  let f ← x.fivePercentDate
  return if t.stamp < f.stamp then f else t

def waitingForTen (x : ConstructionProgress) :=
  x.tenPercentMethod && !x.simplifiedCosts && !x.thresholdYearAlreadyReached &&
    10*x.progressCost < x.totalExpectedCost

def yearOnConstruction (ca : Bool) (x : ConstructionProgress) : Option Int := do
  let method ← constructionMethod460 ca x
  guard (method.longTerm && !(x.tenPercentMethod && x.simplifiedCosts))
  let pct := if x.electFullPCM then 100 else method.regularMinimumPCMpercent
  if pct == 0 then return x.otherMethodCurrent
  guard (x.totalExpectedCost > 0 && x.progressCost ≤ x.totalExpectedCost)
  let other := if pct < 100 then x.otherMethodCurrent else 0
  if x.yearAfterCompletion then return other + x.unreportedRemaining
  if waitingForTen x then return other
  let projected := (Int.ofNat (x.contractPrice*x.progressCost)) -
    Int.ofNat (x.taxCostDeductibleToDate*x.totalExpectedCost)
  let dollars := DRD.ratio pct (100*x.totalExpectedCost) projected.natAbs
  let income := if projected < 0 then -(Int.ofNat dollars) else Int.ofNat dollars
  return other + income - x.recognizedPCMNetBefore

def smallLookback (x : ConstructionProgress) :=
  x.completedWithinTwoYears && x.receiptsYears > 0 && x.receiptsYears ≤ 3 &&
    x.contractPrice ≤ 1000000 && 100*x.receiptsYears*x.contractPrice ≤ x.totalAnnualizedReceipts

def entityLooksBack (x : ConstructionProgress) :=
  x.passThrough && x.peakFiveBP < 5000 && x.substantiallyAllUS

def withinLookbackTen (actual revised : Int) : Bool :=
  decide (10*(actual-revised).natAbs ≤ revised.natAbs)

def currentAdjustmentWithinTen (x : ConstructionProgress) :=
  x.postCompletion && withinLookbackTen x.actualCumulative x.lastLookbackCumulative

def priorWithinTen (x : ConstructionProgress) :=
  !x.priorYears.isEmpty && x.priorYears.all (fun t =>
    withinLookbackTen t.reportedCumulative t.undiscountedRecomputedCumulative)

def exemptByComparison (x : ConstructionProgress) :=
  x.tenPercentLookbackElection && (currentAdjustmentWithinTen x || priorWithinTen x)

def lookbackTaxCents (separate : Bool) (t : ContractComparisonYear) : Option Int :=
  if !separate then t.regularTaxChangeCents else
    let bp := if t.individualMajorityThroughout then t.highestIndividualBP else t.corporateBP
    let tax := DRD.ratio bp 100 t.correctedYearLessOriginal.natAbs
    some (if t.correctedYearLessOriginal < 0 then -(tax:Int) else (tax:Int))

def lookbackInterest460 (x : ConstructionProgress) : Option Int := do
  let method ← constructionMethod460 false x
  guard (method.longTerm && method.regularMinimumPCMpercent > 0 && x.completionOrAdjustmentYear &&
    x.computationAndPeriodsVerified)
  if smallLookback x || exemptByComparison x then return 0
  let amounts ← x.priorYears.mapM fun t => do
    let change ← lookbackTaxCents (entityLooksBack x) t
    let n := Reciprocal.interestCents change.natAbs t.overpaymentRatePeriods
    pure (if change < 0 then -(n:Int) else (n:Int))
  return amounts.sum

def contractorRules (q : ConstructionProgress) : List Finding :=
  let c := q.contract
  let m := constructionMethod460 false q
  let selected := m.getD ⟨false,false,false,0,false,false,false⟩
  let long := selected.longTerm
  let construction := long && !q.manufacture
  let small := construction && Alt.smallContract c
  let taxable := yearOnConstruction false q
  let valid := taxable.isSome
  let pcm := long && selected.regularMinimumPCMpercent > 0
  let separate := entityLooksBack q
  let later := currentAdjustmentWithinTen q
  let every := priorWithinTen q
  let waived := exemptByComparison q
  let ten := q.tenPercentMethod && !q.simplifiedCosts
  let delayed := waitingForTen q
  let due := pcm && q.completionOrAdjustmentYear && !(smallLookback q || waived)
  let owed := lookbackInterest460 q
  let rule := instructionIf long
  [balanceIf valid (taxable.getD 0) ++ reviewIf (!valid) "Verify completion, elected method, allocable costs and separate non-PCM adjustments.",
   instructionIf pcm "Apply mandatory completion method and look-back subject to exceptions.",
   ratioIf pcm q.progressCost q.totalExpectedCost,
   centsIf owed.isSome (owed.getD 0).natAbs ++ instructionIf (owed.getD 0 < 0) "Interest receivable." ++ instructionIf (owed.getD 0 > 0) "Interest payable." ++ reviewIf (due && owed.isNone) "Establish each taxable-year cost, tax and interest interval.",
   amountIf (pcm && q.yearAfterCompletion) q.unreportedRemaining ++ instructionIf pcm "Interest due increases procedural tax for completion or later adjustment year excluding estimated income taxes.",
   instructionIf due "Determine solely for interest.",
   instructionIf due "Rerun allocation with actual price and costs in each prior year.",
   instructionIf due "Determine overpayments and underpayments from changed allocations.",
   instructionIf due "Compound adjusted overpayment rate daily.",
   instructionIf due "Discount later adjustments to completion at contemporary federal midterm rate unless electing out.",
   instructionIf q.simplifiedCosts "Authorized cost allocation alternative.",
   instructionIf (smallLookback q) "Exempt from interest.",
   amountIf q.completedWithinTwoYears q.contractPrice,
   amountIf q.completedWithinTwoYears 1000000,
   shareIf (q.receiptsYears > 0) q.totalAnnualizedReceipts (100*q.receiptsYears),
   instructionIf q.completedWithinTwoYears "Completion within two years.",
   rule "Apply (e)(2) and (f)(3) analogues.",
   instructionIf separate "Entity treatment.",
   instructionIf separate "Apply look-back at entity level.",
   instructionIf separate "Use simplified highest rate for year.",
   instructionIf separate "Treat additional income times highest rate as underpayment.",
   instructionIf separate "Treat decrease times rate as overpayment.",
   instructionIf separate "Entity pays or receives interest.",
   instructionIf (q.passThrough && q.peakFiveBP ≥ 5000) "Closely held pass-through excluded.",
   instructionIf (q.passThrough && !q.substantiallyAllUS) "Source condition failed.",
   rule "Identify entity and highest rate.",
   rule "Apply highest rate each year.",
   rule "Use §11 maximum normally.",
   rule "Use §1 maximum where individuals continuously own more than half directly or through pass-throughs.",
   rule "Apply pass-through definition.",
   rule "Partnership.",
   rule "S corporation.",
   rule "Trust.",
   ratioIf q.passThrough q.peakFiveBP 10000,
   instructionIf ten "Modified 10 percent method.",
   rule "Apply timing definitions.",
   instructionIf delayed "Move items to first threshold year.",
   amountIf ten ((q.totalExpectedCost+9)/10),
   rule "Apply consistently to contracts entered in election or later years.",
   instructionIf q.simplifiedCosts "Incompatible with ten-percent method.",
   rule "Use elected ten-percent method for look-back too.",
   instructionIf (waived && later) "Skip post-completion reapplication.",
   balanceIf later q.actualCumulative,
   shareIf later q.lastLookbackCumulative.natAbs 10,
   instructionIf (waived && every) "Skip where every prior contract year within tolerance.",
   rule "Test actual cumulative taxable income and loss through each prior contract year.",
   rule "Tolerance ten percent of corresponding absolute cumulative look-back income or loss.",
   rule "Define look-back timing.",
   rule "Contract year includes any year of recognized income.",
   rule "Compute hypothetical income or loss under actual allocations.",
   rule "Use undiscounted post-completion amounts for tolerance.",
   instructionIf q.tenPercentLookbackElection "Bind completion years going forward until consent to revoke.",
   rule "Fix §6621 overpayment rate at starting quarter.",
   rule "Split interest into accrual periods.",
   rule "Start day following ordinary return deadline.",
   rule "End on next ordinary deadline.",
   rule "Ignore extensions.",
   amountIf pcm q.taxCostDeductibleToDate ++ instructionIf pcm "Allocate direct and causally related costs including research.",
   amountIf (pcm && (q.costPlus || q.usContract)) q.identifiedAdditionalCosts,
   rule "Capitalize interest under §263A(f) principles.",
   rule "Specify production period separately.",
   optionalDate (constructionInterestStart q),
   optionalDate q.commencement,
   optionalDate q.fivePercentDate,
   optionalDate q.completion,
   rule "Test §263A(f)(1)(B)(iii) by contract or by property for accrual method.",
   rule "Omit specified costs.",
   rule "Independent research.",
   rule "Unsuccessful bids.",
   rule "Marketing, selling and advertising.",
   rule "Independent research exceptions.",
   rule "Research directly attributable to existing contract.",
   rule "Research under agreement to perform.",
   amountIf pcm q.progressCost ++ instructionIf true "Disregard bonus depreciation in measuring completion costs of qualified property.",
   rule "§168(k)(2) property with recovery period at most seven years.",
   rule "Apply long-term definitions.",
   rule "Federal contract test.",
   rule "U.S. or its agency or instrumentality party.",
   rule "Covered subcontract.",
   rule "Exclude specified taxable entities under §168(h)(2)(D).",
   instructionIf (long && selected.regularMinimumPCMpercent == 0) "Exempt from mandatory regular PCM and specified cost allocation.",
   instructionIf selected.residentialOutsideMandatoryPCM "Apply residential exception with contract-entry taxable-year cutoff.",
   instructionIf small "Other qualifying nonshelter construction.",
   countIf small c.estimatedMonths,
   instructionIf c.receipts448c "Meets §448(c) in year entered.",
   instructionIf selected.mandatory263AUnder460e1 "Capitalize despite cost exception. Use two years for homes and three years for newly exempt nonhome residences.",
   rule "Measure noncorporate and nonpartnership receipts analogously.",
   rule "Treat required §481 method change as initiated and consented.",
   rule "Include building, reconstruction, rehabilitation, installation of integral components and realty improvement.",
   rule "Identify residential contracts from estimated costs at entry-year close.",
   ratioIf construction c.costAtMostFourUnitHomes c.estimatedTotal,
   rule "Dwellings in buildings with four or fewer units.",
   rule "Include directly related on-site improvements.",
   rule "Each townhouse or rowhouse separate.",
   ratioIf construction c.costAllResidential c.estimatedTotal,
   rule "Expanded test omits four-unit maximum.",
   rule "Apply long-term definitions.",
   instructionIf long "Manufacture, building, installation or construction extending past entry taxable year.",
   instructionIf q.manufacture "Require either manufacturing condition.",
   instructionIf q.uniqueNotInventoried "Unique item not usually in finished inventory.",
   countIf q.manufacture q.normalMonths,
   rule "Regulatory segregation or combination.",
   rule "Combine interdependent contracts.",
   rule "Separate aggregated stand-alone contracts.",
   optionalDate q.commencement ++ instructionIf true "First allocable cost excluding bidding and negotiation.",
   rule "Apply Treasury implementing rules."]

def apartmentsBegun (fiscal : Bool) : ConstructionProgress :=
  { contract := Alt.firstPeriod fiscal, contractPrice := 1500000, totalExpectedCost := 1000000,
    progressCost := 200000, taxCostDeductibleToDate := 200000 }

theorem taxable_year_start_controls_expansion_even_for_same_august_sale :
    yearOnConstruction false (apartmentsBegun false) = some 70000 ∧
    yearOnConstruction false (apartmentsBegun true) = some 0 ∧
    yearOnConstruction true (apartmentsBegun true) = some 70000 := by decide +kernel

theorem loss_lookback_tolerance_uses_absolute_recomputed_income :
    withinLookbackTen (-1100) (-1000) = true ∧
    withinLookbackTen (-1101) (-1000) = false ∧
    withinLookbackTen 1 0 = false := by decide +kernel
end TaxLaw.CorporateEarningsLaw
