import TaxLaw.ReviewEvidence
import TaxLaw.StateRecoveryAdjustments
import TaxLaw.SourceDeductions
import TaxLaw.DistributionsBeforeEighteen
import TaxLaw.StateEstimatePeriods
import TaxLaw.AerospaceTransmittals

namespace TaxLaw.CaliforniaEvidence
open Lean CodeConstructionLaw ReviewEvidence
open California (Date)

inductive Signer where
  | integratedPestAdviser (independent stateCertified : Bool)
  | stateAgriculturalCommissionerOrAdviser
  | other
  deriving Repr, ToJson, FromJson

structure Certificate where
  signer : Signer
  written : Bool
  explainsNecessityToRestoreAffectedVineyard : Bool
  retainedForAudit : Bool
  deriving Repr, ToJson, FromJson

def acceptable (c : Certificate) :=
  c.written && c.explainsNecessityToRestoreAffectedVineyard &&
    match c.signer with
    | .stateAgriculturalCommissionerOrAdviser => true
    | .integratedPestAdviser independent certified => independent && certified
    | .other => false

structure Vineyard where
  vines : Machine.Vines
  claimingDepreciation : Bool
  record : Option Certificate
  deriving Repr, ToJson, FromJson

def vineyard (x : Vineyard) : List (Norm Effect) :=
  let obtained := x.record.any acceptable
  let result := ExpenseLaw.replacement false {x.vines with writtenIndependentCertificate := obtained}
  let applies := result.isSome && x.claimingDepreciation
  [clause result.isSome False (.units "years for the selected classification or ADS class life"
     ((result.map (·.years)).getD 0)),
   clause applies False (.duty "Obtain the written restoration certification and retain it for future audit."),
   clause applies False (.finding "Obtained from an authorized signer" obtained),
   clause applies False (.finding "Obtained and retained" (obtained && x.record.any (·.retainedForAudit)))]

def replanting : Vineyard :=
  ⟨ExpenseLaw.vineyardIn 1997,true,some ⟨.stateAgriculturalCommissionerOrAdviser,true,true,true⟩⟩

theorem signer_alternatives :
    acceptable ⟨.stateAgriculturalCommissionerOrAdviser,true,true,true⟩ ∧
    !acceptable ⟨.integratedPestAdviser false true,true,true,true⟩ ∧
    !acceptable ⟨.integratedPestAdviser true true,false,true,true⟩ ∧
    ((vineyard {replanting with record := none}).map judge)[3]? =
      some (.enacted (.finding "Obtained and retained" false)) := by decide +kernel

/-- IRC §215 (2015) qualifying amounts for a single instrument, in whole
    dollars. Calculate each period under Schedule CA and the whole-year
    comparison under §17302(a) from the same pre-support AGIs. -/
structure Support where
  nonresidentOrPartYear : Bool
  qualifyingFormer215 : Bool
  executed : Date
  expressOptInModification : Option Date
  amountsAsOf : Date
  qualifyingResidentDollars : Nat
  qualifyingNonresidentDollars : Nat
  californiaAGI : Int
  totalAGI : Int
  deriving Repr, ToJson, FromJson

def supportAmounts (x : Support) : Option (Nat × Nat) := do
  let resident := x.qualifyingResidentDollars
  let nonresident := x.qualifyingNonresidentDollars
  let prorated ← Sourced.ratable nonresident x.californiaAGI x.totalAGI
  let uniform ← Sourced.ratable (resident + nonresident) x.californiaAGI x.totalAGI
  return (resident + prorated, uniform)

def support (x : Support) : List (Norm Effect) :=
  let scope := x.nonresidentOrPartYear && x.qualifyingFormer215
  let valid := x.executed.valid && x.amountsAsOf.valid && x.executed.stamp ≤ x.amountsAsOf.stamp &&
    !x.expressOptInModification.any (fun d => !d.valid || d.stamp < x.executed.stamp)
  let excluded := x.executed.year > 2025 ||
    x.expressOptInModification.any (fun d => d.year > 2025 && d.stamp ≤ x.amountsAsOf.stamp)
  let usable := scope && valid && !excluded
  let r := supportAmounts x
  let (form,annual) := r.getD (0,0)
  [clause (scope && !valid) False (.conflict "Instrument, modification and payment chronology."),
   clause (scope && valid) excluded (.right "Apply the former §215 deduction allocation."),
   clause (usable && r.isNone) False (.missing "Positive pre-deduction total AGI."),
   clause (usable && r.isSome) False (.units "dollars using Schedule CA period allocation" form),
   clause (usable && r.isSome) False (.units "dollars using one ratio for the year" annual),
   clause (usable && r.isSome && form != annual) False
     (.conflict "Schedule CA gives full weight to resident payments under §17301.3(a). Applying §17302(a)'s ratio to the whole year differs.")]

def move : Support :=
  ⟨true,true,⟨2022,12,31⟩,none,⟨2025,12,31⟩,4000,6000,40000,100000⟩

theorem resident_difference :
    supportAmounts move = some (6400,4000) ∧
    supportAmounts {move with qualifyingResidentDollars := 0} = some (2400,2400) ∧
    supportAmounts {move with californiaAGI := 120000} = some (10000,10000) :=
  by decide +kernel

/-- Treat a growth-period excess correction under (d)(5) separately
    from a traditional IRA distribution after the growth period. -/
inductive Withdrawal where
  | growthExcess (principalCents attributableNetIncomeCents : Nat)
  | afterGrowth (taxableCents exception72tCents : Nat)
  deriving Repr, ToJson, FromJson

structure Account where
  taxableYearBegins : Nat
  event : Withdrawal
  deriving Repr, ToJson, FromJson

def retirement (x : Account) : List (Norm Effect) :=
  let active := x.taxableYearBegins ≥ 2026
  [clause active False (.reference "US:530A/d/2"),
   clause active False (.conflict "RTC §17509.5(b) refers to a basis provision containing no tax rate.")] ++
  match x.event with
  | .growthExcess n i =>
    [clause active False (.units "excluded excess principal in cents" n),
     clause active False (.units "federal §530A(d)(5)(C) additional tax in cents" i),
     clause active False (.units "California §17509.5(c) additional tax on excess return in cents" 0)]
  | .afterGrowth taxable excepted =>
    let ok := excepted ≤ taxable
    [clause (active && !ok) False (.conflict "§72(t) exception exceeds the taxable amount."),
     clause (active && ok) False (.reference "CA:17085"),
     clause (active && ok) False (.ratio ((taxable-excepted : Nat) : Int) 40)]

theorem no_growth_surcharge (n i : Nat) :
    ((retirement ⟨2026,.growthExcess n i⟩).map judge)[4]? =
       some (.enacted (.units "California §17509.5(c) additional tax on excess return in cents" 0)) ∧
    ProtectedLaw.before18 true (17,.excessContributedInGrowthPeriod n i) =
       some (.excludedAndDistributeeAdditionalTax n 0) := ⟨rfl,rfl⟩

theorem early_ira_exception :
    ((retirement ⟨2026,.afterGrowth 500000 200000⟩).map judge)[4]? =
      some (.enacted (.ratio 300000 40)) ∧
    ((retirement ⟨2026,.afterGrowth 500000 500000⟩).map judge)[4]? =
      some (.enacted (.ratio 0 40)) := by decide +kernel

open IncomeDeductionsLaw (CAEstimateYear caBaseForEstimate requiredEstimate stateParts stateTarget season)

structure Estimated where
  year : CAEstimateYear
  proposedAnnualCents : Nat
  annualizedTaxDollars : Payments.Four
  deriving Repr, ToJson, FromJson

def recalculated (x : Estimated) :=
  season (stateParts x.year.year (requiredEstimate x.year)) (stateTarget x.year.year x.annualizedTaxDollars)

def estimates (x : Estimated) : List (Norm Effect) :=
  let applies := x.year.year ≥ 2009 && !x.year.farmerOrFisher
  let valid := IncomeDeductionsLaw.validEstimateFacts x.year && x.annualizedTaxDollars.last == caBaseForEstimate x.year
  let run := applies && valid
  let annual := requiredEstimate x.year
  [clause (applies && !valid) False (.conflict "Regular and annualized schedules must use the same full-year tax."),
   clause run False (.finding "Proposed annual amount agrees with the computed requirement" (x.proposedAnnualCents == annual)),
   clause run False (.units "required annual payment in cents" annual)] ++
    (IncomeDeductionsLaw.asFour (recalculated x)).map fun t => clause run False (.cents t)

theorem recomputation_conserves (x : Estimated) (ordinary : x.year.farmerOrFisher = false)
    (common : x.annualizedTaxDollars.last = caBaseForEstimate x.year) :
    (recalculated x).sum = requiredEstimate x.year := by
  have upper : requiredEstimate x.year ≤ 90 * caBaseForEstimate x.year := by
    simp only [requiredEstimate, ordinary, Bool.false_eq_true, ↓reduceIte]
    split
    · exact Nat.zero_le _
    · simp only [Payments.safeCents]
      grind
  have cap : (stateParts x.year.year (requiredEstimate x.year)).sum ≤
      (stateTarget x.year.year x.annualizedTaxDollars).last := by
    rw [IncomeDeductionsLaw.total_after_2008]
    unfold stateTarget
    split <;> simpa [IncomeDeductionsLaw.targets, common] using upper
  exact (IncomeDeductionsLaw.annual_recapture _ _ cap).1.trans (IncomeDeductionsLaw.total_after_2008 ..)

def estimatedYear : Estimated :=
  ⟨{IncomeDeductionsLaw.stateExample 120000 with taxIncludingApplicableSurcharge := 18000, prior := none},
    1800000,⟨100,12000,14500,18000⟩⟩

theorem correct_annual_input :
    requiredEstimate estimatedYear.year = 1620000 ∧
    (recalculated estimatedYear).sum = 1620000 := by decide +kernel

/-- Read the left side of T=T*X as the allocation in dollars and the
    right T as the rate factor. Preserve the collision in the printed text. -/
def aerospace (x : IncomeDeductionsLaw.FederalContractClaim) : List (Norm Effect) :=
  let district := x.active && x.district
  let conflict := x.taxPaidBasis && x.useTaxSelfAccrued
  [clause (x.active && !x.district) False (.finding "Local aggregate equals the required refund"
     (x.totalLocalDeductions == x.requiredLocalTotal)),
   clause (district && conflict) False (.conflict "Contradictory paid and self-accrued practices."),
   clause (district && !conflict) x.useTaxSelfAccrued (match x.transit with
     | some (n,d) => .ratio n d
     | none => .missing "Covered tax-paid practice, factor, district share and nonzero total."),
   clause (district && x.transit.isSome) False
     (.conflict "Printed T=T*X reuses T. The computed amount interprets the first T as the refund."),
   clause (district && x.useTaxSelfAccrued && !conflict) False
     (.units "refund in dollars allocated where self-accrued tax was reported" x.selfAccruedRefundHere)]

def localClaim := IncomeDeductionsLaw.contractorCut true .location

theorem district_scope :
    ((aerospace localClaim).map judge)[2]? = some .unmet ∧
    IncomeDeductionsLaw.wholeContractDollars {localClaim with district := true} = some 25000 ∧
    ((aerospace {localClaim with district := true, taxPaidBasis := false, useTaxSelfAccrued := true}).map judge)[2]? =
      some .excepted := by decide +kernel

end TaxLaw.CaliforniaEvidence
