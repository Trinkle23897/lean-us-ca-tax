import TaxLaw.AgriculturalLandTitles
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive EstateOutlay where
  | depletion | principal | investedInterest | propertyTax | corporateIncomeOrIncomeFranchise
  | ordinaryNecessary (chargedInPeriod : Bool) | other
  deriving Repr, DecidableEq, ToJson, FromJson
def eligibleExpenses (charges : List (EstateOutlay × Nat)) :=
  ((charges.filter (fun c => c.1 == .ordinaryNecessary true)).map Prod.snd).sum
structure IncomeEvidence where
  sufficientImputedRent : Option Nat
  leasedHistoric : Bool
  currentRenegotiatedRent : Option Nat
  permittedPrudentGrossExcludingSaleAndRecreation : Nat
  prudentRecreation : Nat
  recreationActualOrRebutted : Bool
  charges : List (EstateOutlay × Nat)
  operatingReturnExLand : Nat
  depreciableAssetAmortization : Nat
  operatorAndManagementCompensation : Nat
  contractMinimum : Option Nat
  perennial : Bool
  typicalRotationGross : Nat
  typicalRotationIncome : Nat
  deriving Repr, ToJson, FromJson
def imputedReceipts (historic : Bool) (x : IncomeEvidence) :=
  if historic && x.leasedHistoric && x.sufficientImputedRent.isSome then x.currentRenegotiatedRent
  else x.sufficientImputedRent
def restrictedReceipts (historic : Bool) (x : IncomeEvidence) : Option Nat := do
  let recreation := if historic || x.recreationActualOrRebutted then x.prudentRecreation else 0
  let gross ← if x.sufficientImputedRent.isSome then imputedReceipts historic x
    else some (x.permittedPrudentGrossExcludingSaleAndRecreation+recreation)
  return if !historic && x.perennial then max gross x.typicalRotationGross else gross
def operatingAdjustments (historic : Bool) (x : IncomeEvidence) :=
  if !historic && x.sufficientImputedRent.isNone then
    x.operatingReturnExLand+x.depreciableAssetAmortization+x.operatorAndManagementCompensation
  else 0
structure IncomeCapitalization where
  title : LandInstrument
  income : IncomeEvidence
  ownerOccupiedSingleFamily : Bool
  commercialTimber : Bool
  acresTimes100 : Nat
  septemberYieldsBp : List Nat
  landRiskBp : Nat
  estimatedTaxRateBp : Nat
  assessmentRatioBp : Nat
  remainingImprovementLife : Nat
  perennialAmortizationBp : Nat
  forbidComparison : Bool
  unrestricted110 : Nat
  unrestricted110_1 : Nat
  determining1975ForComparison : Bool
  reasonableFeeCost : Nat
  instrumentIncludesProductiveImprovements : Bool
  deriving Repr, ToJson, FromJson
def historicalUnit (x : IncomeCapitalization) := historicForLien x.title
def openIncomeUnit (x : IncomeCapitalization) :=
  openLandForLien x.title && !identifiedHabitat x.title.use && !x.commercialTimber
def annualStipulation (x : IncomeCapitalization) : Rat :=
  let n := x.income.contractMinimum.getD 0
  if historicalUnit x then n else (n : Rat)*x.acresTimes100/100
def netBeforeMinimum (x : IncomeCapitalization) : Option Rat :=
  let k := historicalUnit x
  (restrictedReceipts k x.income).map fun (gross : Nat) =>
    (gross : Rat)-eligibleExpenses x.income.charges-operatingAdjustments k x.income
def netForProperty (x : IncomeCapitalization) : Option Rat := do
  let n ← netBeforeMinimum x
  let declared := x.income.contractMinimum.isSome
  guard (declared || n≥0)
  return if declared then max n (annualStipulation x) else n
def interestForEstate (historic : Bool) (year : Nat) (rates : List Nat) : Option Nat :=
  if year==2025 then
    some (RestrictedLand.interest (if historic then .historical false 1 else .openLand 0))
  else if rates.length==(if historic then 1 else 5) then some (RestrictedLand.nearestQuarter rates.sum rates.length)
  else none
def interestAtLien (x : IncomeCapitalization) :=
  interestForEstate (historicalUnit x) x.title.lien.year x.septemberYieldsBp
def investmentRisk (x : IncomeCapitalization) : Nat :=
  if historicalUnit x then (if x.ownerOccupiedSingleFamily then 400 else 200) else x.landRiskBp
def propertyTaxComponent (x : IncomeCapitalization) : Rat :=
  (x.estimatedTaxRateBp : Rat)*x.assessmentRatioBp/10000
def improvementComponent (x : IncomeCapitalization) : Option Rat := do
  if historicalUnit x then
    guard (x.remainingImprovementLife>0)
    return (10000 : Rat)/x.remainingImprovementLife
  if !x.commercialTimber && x.income.perennial then
    let n ← netBeforeMinimum x
    if n>x.income.typicalRotationIncome then return x.perennialAmortizationBp
  return 0
def yieldRateBp (x : IncomeCapitalization) : Option Rat := do
  let base ← interestAtLien x
  let amortization ← improvementComponent x
  let rate := (base : Rat)+investmentRisk x+propertyTaxComponent x+amortization
  guard (rate>0)
  return rate
def rawCapitalValue (x : IncomeCapitalization) : Option Rat := do
  guard (openIncomeUnit x || historicalUnit x)
  return (← netForProperty x)*10000/(← yieldRateBp x)
def incomeUnderRestriction (x : IncomeCapitalization) : Option Rat := do
  let value ← rawCapitalValue x
  return if x.forbidComparison then value else min value (min x.unrestricted110 x.unrestricted110_1 : Nat)
def optionPrice (b : Bool) (amount : Option Rat) := measured (b && amount.isSome) (amount.getD 0)
def assessmentPortion (x : IncomeCapitalization) (value : Rat) := value*x.assessmentRatioBp/10000
def incomeValuationRows (src : String) (x : IncomeCapitalization) : Plan RegionalEffect :=
  let hist := src == "439.2"
  let active := if hist then historicalUnit x else openIncomeUnit x
  let p := x.income
  let rate := yieldRateBp x
  let reported := interestAtLien x
  let yield := reported.getD 0
  let amount := incomeUnderRestriction x
  let rent := imputedReceipts hist p
  let gross := restrictedReceipts hist p
  let fallback := p.sufficientImputedRent.isNone
  let applied := regionalRow active "Use income capitalization without comparable sale values." ++
    seek (active && amount.isNone) "Verify yield series, rent evidence, useful life, annual net income and positive capitalization rate."
  let annual := optionPrice active (netForProperty x)
  let rented := regionalAmount (active && rent.isSome) (rent.getD 0) ++
    regionalRow (active && !fallback) (if hist && p.leasedHistoric then "Impute renegotiated rent at current restricted conditions."
      else "Impute fair rent from actual and typical comparable uses, leases and owner-paid taxes.")
  let prudent := regionalRow (active && fallback) "Use expected restricted yield under prudent management." ++
    regionalRow (active && fallback && !hist && !p.recreationActualOrRebutted) "Exclude speculative recreation."
  let minimum := measured (active && p.contractMinimum.isSome) (annualStipulation x)
  let revenue := regionalAmount (active && gross.isSome) (gross.getD 0)
  let spending := regionalAmount active (eligibleExpenses p.charges+operatingAdjustments hist p)
  let component := fun b (r : Rat) => exactPercent (active && b) (r/100)
  let total := fun b => component (b && rate.isSome) (rate.getD 0)
  let interest := fun b => dueOn (active && b) ⟨x.title.lien.year-1,10,1⟩ ++
    component (b && reported.isSome) yield
  let risk := fun b => component b (investmentRisk x)
  let property := fun b => component b (propertyTaxComponent x)
  let years := improvementComponent x
  let amortize := fun b => component (b && years.isSome) (years.getD 0)
  let raw := optionPrice active (rawCapitalValue x)
  let capped := optionPrice active amount
  let owner := x.ownerOccupiedSingleFamily
  if hist then
    ⟨src,[applied,annual,rented,prudent,minimum,revenue,spending,
      total owner,interest owner,risk owner,property owner,amortize owner,
      total (!owner),interest (!owner),risk (!owner),property (!owner),amortize (!owner),
      capped,raw,optionPrice active (amount.map (assessmentPortion x))]⟩
  else
    ⟨src,[applied,annual,rented,prudent,minimum,revenue,spending,
      total true,interest true,risk true,property true,amortize true,raw,capped,
      regionalAmount (active && x.determining1975ForComparison) (min 2000 x.reasonableFeeCost),
      regionalRow (active && x.instrumentIncludesProductiveImprovements) "Assess contributing improvements by same method."]⟩
def orchardCash : IncomeCapitalization :=
  ⟨restrictedSite (.williamson true),
    ⟨none,false,none,6500000,1700000,false,[(.ordinaryNecessary true,800000),(.principal,500000)],
     50000,50000,100000,none,true,6300000,4800000⟩,false,false,12000,[],100,100,10000,0,50,
    false,360000000,180000000,true,2600,true⟩
def restoredHall : IncomeCapitalization :=
  {orchardCash with
    title := restrictedSite (.historical50280 true),
    income := {orchardCash.income with sufficientImputedRent := some 7000000, perennial := false},
    remainingImprovementLife := 50}
theorem distinct_capital_methods :
    incomeUnderRestriction orchardCash = some 100000000 ∧
    yieldRateBp restoredHall = some 1125 ∧
    yieldRateBp {restoredHall with ownerOccupiedSingleFamily := true} = some 1325 := by decide +kernel
end TaxLaw.StateProcedureLaw
