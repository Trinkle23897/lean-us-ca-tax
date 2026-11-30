import TaxLaw.BusinessCreditOrder
import TaxLaw.EmployerPayrollEntitlements
import TaxLaw.RetirementCreditPeriods
import TaxLaw.EmployersCoveringLeave
import TaxLaw.ShopAndBuildingCredit
import TaxLaw.OilAndGasPhaseout
import TaxLaw.ChipElectionAndMarkets
import TaxLaw.NuclearCreditShares
import TaxLaw.CleanInvestmentByProperty
import TaxLaw.ProductionAndSaleOfParts
import TaxLaw.OxideClaims
import TaxLaw.CleanFuelSale
import TaxLaw.AdvancedEnergyLetter
import TaxLaw.GasAwardRound
import TaxLaw.NonconventionalFuel
import TaxLaw.AlternativeVehicleBasis
import TaxLaw.CoalAsPriorProduction
import TaxLaw.LegacyInvestmentElection
import TaxLaw.SpiritsCaseCost
import TaxLaw.AccessByEmployer
import TaxLaw.SharedEmploymentWages
import TaxLaw.RehabilitationCosts
import TaxLaw.InvestmentDisposition

namespace TaxLaw.BusinessCreditsLaw
open Lean

/-- 2025 direct claims for the taxpayer, or amounts wholly attributable
    to one active shareholder. Wages and premiums start gross of the
    federal deduction disallowance. Income inputs already reflect any
    depreciation or disposition effect of the reported basis adjustment. -/
inductive EarnedCredit where
  | tips (q : TipYear)
  | differential (q : DutyYear)
  | startup (q : NewPlan)
  | automatic (q : AutoPlan)
  | militarySpouse (q : SpouseSponsor)
  | shop (q : SmallShop)
  | leave (q : FamilyLeavePolicy)
  | childcare (q : EmployerCare)
  | house (q : EfficientResidence)
  | market (q : MarketIssue)
  | gas (q : MarginalProduction)
  | foundry (q : FoundryInvestment)
  | cleanPlant (q : CleanPlant)
  | hydrogen (q : CleanHydrogen)
  | manufactured (q : ComponentSale)
  | sequestration (q : CaptureClaim)
  | farmFuel (q : AgriDieselSale)
  | transport (q : CleanFuelSale)
  | coalUnit (q : CoalProject)
  | gasCreditBalance (q : GasAward)
  | energyFactory (q : FactoryInterest)
  | oldProduction (q : FuelHistory)
  | oldVehicle (q : PriorVehicle)
  | legacyPower (q : RenewableClaim)
  | legacyAsset (q : LegacyInvestment)
  | spirits (q : SpiritsYear)
  | access (q : AccessYear)
  | employment (q : CrewYear)
  | restoration (q : RestorationClaim)
  deriving Repr, ToJson, FromJson

def componentAsked : EarnedCredit → CreditSection
  | .tips _ => .c45B
  | .differential _ => .c45P
  | .startup _ => .c45E
  | .automatic _ => .c45T
  | .militarySpouse _ => .c45AA
  | .shop _ => .c45R
  | .leave _ => .c45S
  | .childcare _ => .c45F
  | .house _ => .c45L
  | .market _ => .c45D
  | .gas _ => .c45I
  | .foundry _ => .c48D
  | .cleanPlant p => if p.election == .cleanInvestment then .c48E else .c45Y
  | .hydrogen _ => .c45V
  | .manufactured _ => .c45X
  | .sequestration _ => .c45Q
  | .farmFuel _ => .c40A
  | .transport _ => .c45Z
  | .coalUnit _ => .c48A
  | .gasCreditBalance _ => .c48B
  | .energyFactory _ => .c48C
  | .oldProduction _ => .c45K
  | .oldVehicle _ => .c30B
  | .legacyPower _ => .c45
  | .legacyAsset _ => .c48
  | .spirits _ => .c5011
  | .access _ => .c44
  | .employment q => if q.people.any (·.hiring.isSome) then .c51 else .c1396
  | .restoration _ => .c47

def applicationUses (x : EarnedCredit) (k : String) : Bool :=
  let primary := componentAsked x
  if k == "US:46" then investmentSection primary && primary != .c48B else
  match x with
  | .employment q =>
    (k == "US:51" && q.people.any (·.hiring.isSome)) ||
    (k == "US:52" && q.share.isSome) ||
    ((k == "US:1396" || k == "US:1397") && q.people.any (·.zone.isSome))
  | .restoration q => k == "US:47" || (k == "US:49" && q.financing.atRisk465)
  | _ => creditCitation primary == k

structure IssuedCredit where
  lot : CreditLot
  federalExpenseDisallowed : Nat
  ordinaryBasisReduction : Nat
  deriving Repr, DecidableEq, ToJson

def currentLot (code : CreditSection) (n : Nat) : CreditLot :=
  {component := code,origin := 2025,dollars := n,firstCarryYear := 2024}
def employerIssue (code : CreditSection) (n : Nat) : IssuedCredit :=
  ⟨currentLot code n,n,0⟩

-- Divide a single Form 8846 into the old and new portions. Round the
-- combined form once. The newly eligible beauty portion cannot go to 2024.
def tipIssues (t : TipYear) : List IssuedCredit :=
  if t.electOut then [] else
    let restaurant := {t with months := t.months.filter (·.service == .foodOrBeverage)}
    let first := DRD.ratio 1 tipTaxDenominator (tipTax restaurant)
    let newAmount := DRD.ratio 1 tipTaxDenominator (tipTax t) - first
    [employerIssue .c45B first,⟨{currentLot .c45B newAmount with firstCarryYear := 2025},newAmount,0⟩]

def creditFromWork : EarnedCredit → Option (List IssuedCredit)
  | .tips x => if tipLedgerKnown x || x.electOut then some (tipIssues x) else none
  | .differential x => do
    guard (dutyKnown x && x.allocation == .direct)
    let n := if dutyBlocked x then 0 else DRD.ratio 1 5 (militaryBase x)
    return [employerIssue .c45P n]
  | .startup x => do
    guard (knownPlanFacts x)
    let n := DRD.ratio 1 2 (startupHalves x) + DRD.ratio 1 10000 (creditIncrease x)
    return [employerIssue .c45E n]
  | .automatic x =>
    some [⟨currentLot .c45T (autoAmount x),0,0⟩]
  | .militarySpouse x => do
    guard (spouseKnown x)
    return [⟨currentLot .c45AA (spouseTotal x),0,0⟩]
  | .shop x => do
    guard (shopKnown x && !x.organization501cExempt501a)
    return [employerIssue .c45R (healthBill x).allowable]
  | .leave x => do
    guard (leaveKnown x)
    return [employerIssue .c45S (DRD.ratio 1 40000 (leaveCredit x))]
  | .childcare x => do
    guard (careKnown x && !x.eventsAtClose.any careTrigger)
    let n := childCareBill false x
    let cents ← x.properPropertyCreditCents
    guard (cents ≤ n*100 && cents ≤ 25*((x.facilities.filter (careQualified false)).map capitalCost).sum)
    let capital := DRD.ratio 1 100 cents
    return [⟨currentLot .c45F n,n-capital,capital⟩]
  | .house x => do
    guard (x.firstAcquired.valid && x.substantiallyComplete.valid && x.costsExcluding47And48aConfirmed)
    let n := buildingGrant 2025 x
    return [⟨currentLot .c45L n,0,n⟩]
  | .market x => do
    guard (nmtcKnown x && !marketRecaptureDue x)
    let n := (market2025 x).1
    return [⟨currentLot .c45D n,0,n⟩]
  | .gas x => do
    guard (interestKnown x)
    return [⟨currentLot .c45I (gasGrant x),0,0⟩]
  | .foundry x => do
    guard (foundryKnown x && !x.ownerElects && !x.treasuryExcessDetermination)
    let n := foundryCredit 2025 x
    return [⟨currentLot .c48D n,0,n⟩]
  | .cleanPlant x => do
    guard (x.yearBegins.stamp == 20250101 && plantKnown x && !x.products.directPay6417 && !x.patrons.timelyPatronageElection &&
      !recaptureEmissions x.emissions && x.award.lostEligibility.isNone && !cleanRepairReview x &&
      (Production.alternative (plantGenerator x) || x.labor.recordsRatesAllContractorsAndReliefConfirmed))
    match x.election with
    | .cleanInvestment =>
      let n := cleanITC x
      return [⟨currentLot .c48E n,0,Incentives.basisPart true n⟩]
    | .cleanOutput => return [⟨currentLot .c45Y (cleanPTC x),0,0⟩]
    | _ => none
  | .hydrogen x => do
    guard (cleanKnown x && x.labor.recordsRatesAllContractorsAndReliefConfirmed)
    return [⟨{currentLot .c45V (hydrogenAmount x) with service := some (hydrogenClock x)},0,0⟩]
  | .manufactured x => do
    guard (saleKnown x && x.yearBegan.stamp == 20250101)
    return [⟨currentLot .c45X (componentCredit x),0,0⟩]
  | .sequestration x => do
    guard (x.yearBegan.stamp == 20250101 && captureKnown x && x.recapture == some 0 && !x.assignedToDisposer)
    return [⟨{currentLot .c45Q (calendarCapture x) with service := some (effectiveService x)},0,0⟩]
  | .farmFuel x => do
    guard (agriKnown x && x.onDate.valid2025 && !x.patrons.timelyPatronageElection &&
      x.diversionThisYear.isNone && x.patrons.priorReduction == 0)
    return [⟨currentLot .c40A (DRD.ratio 1 100 (farmCents x)),0,0⟩]
  | .transport x => do
    guard (fuelKnown x && x.yearBegan.stamp == 20250101 && !x.patrons.timelyPatronageElection &&
      x.patrons.priorReduction == 0 && x.facility.labor.recordsRatesAllContractorsAndReliefConfirmed)
    return [⟨currentLot .c45Z (DRD.ratio 1 100 (fuelCreditCents x)),0,0⟩]
  | .coalUnit x => do
    guard (coalKnown x && !coalNeedsRecapture x)
    let n := coalDetermined x
    return [⟨currentLot .c48A n,0,n⟩]
  | .gasCreditBalance x => do
    guard (gasEligibility x && !gasRecapture x && x.project.placed.year < 2025 &&
      x.usedBefore2025 ≤ earnedGasProject x)
    let y := x.project.placed.year
    let lot := {currentLot .c48B (unusedGas x) with origin := y,firstCarryYear := max 2005 (y-1)}
    return [⟨lot,0,0⟩]
  | .energyFactory x => do
    guard (factoryKnown x && (!x.iraProgram || x.labor.recordsRatesAllContractorsAndReliefConfirmed))
    let n := factoryCredit x
    return [⟨currentLot .c48C n,0,n⟩]
  | .oldProduction x => do
    let lot ← remainingOldFuel x
    return [⟨lot,0,0⟩]
  | .oldVehicle x => do
    let lot ← motorBalance x
    return [⟨lot,0,0⟩]
  | .legacyPower x => do
    let lot ← renewableLot x
    return [⟨lot,0,0⟩]
  | .legacyAsset x => do
    guard (assetDetailsKnown x && !x.project.products.directPay6417 && !investmentRepairReview x &&
      x.grantReceivedThisYear == 0 && !x.subjectTo49or50Restriction && !x.progressPaymentsOrPreOctober2008Basis &&
      x.award.lostEligibility.isNone && (legacyPwa x || x.project.labor.recordsRatesAllContractorsAndReliefConfirmed))
    let n := legacyInvestment x
    return [⟨currentLot .c48 n,0,Incentives.basisPart true n⟩]
  | .spirits x => do
    guard (beverageKnown x)
    return [⟨currentLot .c5011 (spiritsCredit x),0,0⟩]
  | .access x => do
    guard (accessKnown x)
    let n := shareOfAccess x
    return [⟨currentLot .c44 n,n-x.capitalCredit,x.capitalCredit⟩]
  | .employment x => do
    let (work,resident) ← annualWorkCredits x
    return [employerIssue .c51 work,employerIssue .c1396 resident]
  | .restoration x => do
    guard (x.unrecoveredProgressQRE ≤ eligibleRestoration x)
    let (share,basis) ← rehabShares x 2025
    let lot := {currentLot .c47 (DRD.ratio 1 100 share) with post2007Rehab := true}
    return [⟨lot,0,DRD.ratio 1 100 basis⟩]

def computedCredits (claims : List EarnedCredit) : Option (List IssuedCredit) := do
  let bills ← claims.mapM creditFromWork
  return bills.flatten

def deductionRestoredToIncome (items : List IssuedCredit) :=
  (items.map IssuedCredit.federalExpenseDisallowed).sum
def grossFuelInclusion (items : List IssuedCredit) :=
  lotTotal ((items.map IssuedCredit.lot).filter (·.component == .c40A))
def propertyBasisDecrease (items : List IssuedCredit) :=
  (items.map IssuedCredit.ordinaryBasisReduction).sum

theorem no_refundable_health_in_gbc (x : SmallShop) (exempt : x.organization501cExempt501a) :
    creditFromWork (.shop x) = none := by simp [creditFromWork,exempt,guard]

end TaxLaw.BusinessCreditsLaw
