import TaxLaw.MarketEntries
import TaxLaw.MerchantFund

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive ShipExpense where
  | vessel | equipment | principal | principalEquipment | research | ordinary | noncompliance | transfer381 | continuingFirm
  deriving Repr, DecidableEq, ToJson, FromJson

structure ConstructionFund where
  corporation : Bool
  opening : Listed.Ledger
  agreedTimely : Bool
  operating : Nat
  operatingDeposited : Nat
  depreciation : Nat
  ownerPart : Nat
  depreciationDeposited : Nat
  saleBasis : Nat := 0
  dispositionOrdinary : Nat := 0
  insurance : Bool := false
  gainsOverSixMonths : Nat := 0
  lossesOverSixMonths : Nat := 0
  shortGains : Nat := 0
  shortLosses : Nat := 0
  eligibleDividend : Nat := 0
  otherDividend : Nat := 0
  taxableInterest : Nat := 0
  exemptInterest : Nat := 0
  stockValue : Nat := 0
  totalMarket : Nat := 0
  authorizedStockBp : Nat := 0
  qualifiedInvestments : Bool := true
  preferredException : Bool := false
  vesselAgreementQualified : Bool := true
  usEquipmentOrException : Bool := true
  purpose : ShipExpense := .vessel
  draw : Nat := 0
  availableBasis : Nat := 0
  qualifiedEntityRelief : Bool := false
  agedAfterDraw : Nat := 0
  depositYear : Nat := 2025
  contractedAtClose : Nat := 0
  determinedExcessAfterCure : Nat := 0
  gainOnDisposition : Nat := 0
  historicalBasisReductions : Nat := 0
  properRestoration : Bool := false
  previousNoBenefitOrdinary : Nat := 0
  previousNoBenefitGain : Nat := 0
  capitalTreatmentEstablished : Bool := false
  taxableCapital : Nat := 0
  section1h : Bool := true
  assessedInterest : Nat := 0
  exemptMerchantRecapture : Bool := false
  deriving Repr, ToJson, FromJson
def depositFleet (x : ConstructionFund) : Listed.Ledger :=
  let pref := x.eligibleDividend/2
  let ordinary := x.operatingDeposited+x.dispositionOrdinary+(x.shortGains-x.shortLosses)+
    x.eligibleDividend-pref+x.otherDividend+x.taxableInterest
  ⟨x.depreciationDeposited+x.saleBasis+x.exemptInterest+pref,
   x.gainsOverSixMonths-x.lossesOverSixMonths,ordinary⟩
def combinedLedger (a b : Listed.Ledger) : Listed.Ledger :=
  ⟨a.capital+b.capital,a.gain+b.gain,a.ordinary+b.ordinary⟩
def netLedger (a b : Listed.Ledger) : Listed.Ledger :=
  ⟨a.capital-b.capital,a.gain-b.gain,a.ordinary-b.ordinary⟩
def fleetPurpose (x : ConstructionFund) :=
  x.vesselAgreementQualified &&
    (x.purpose == .vessel || x.purpose == .principal ||
      ((x.purpose == .equipment || x.purpose == .principalEquipment) && x.usEquipmentOrException))
def fleetTransfer (x : ConstructionFund) :=
  x.qualifiedEntityRelief && (x.purpose == .transfer381 || x.purpose == .continuingFirm)
def staleFleet (x : ConstructionFund) :=
  let year := max 1987 x.depositYear
  let age := 2025-year
  if age < 26 || age > 30 then 0 else (x.agedAfterDraw-x.contractedAtClose)*(age-25)/5
structure FundBill where
  deposited : Listed.Ledger
  cap : Nat
  restoreStockMix : Bool
  taxableIncomeReduction : Nat
  qualifiedDebit : Listed.Ledger
  transferred : Nat
  insufficientBasis : Nat
  compulsoryWithdrawal : Nat
  taxableDebit : Listed.Ledger
  closing : Listed.Ledger
  basisReduction : Nat
  recapture : Nat
  deduction172 : Nat
  specialTaxCents : Nat
  specialInterest : Nat
  newestFirstException : Bool
  deriving Repr, DecidableEq, ToJson
/-- Isolated draw. Additional compulsory and age withdrawals exclude
    overlapping amounts. All amounts are cents. -/
def settleFleet (x : ConstructionFund) : Option FundBill := do
  let dep := depositFleet x
  let depreciation := x.depreciation-x.ownerPart
  guard (x.agreedTimely && x.operatingDeposited ≤ x.operating && x.depreciationDeposited ≤ depreciation &&
    x.qualifiedInvestments && x.authorizedStockBp ≤ 6000 && x.depositYear ≤ 2025)
  let cap := dep.sum+(x.operating-x.operatingDeposited)+(depreciation-x.depreciationDeposited)
  let allFunds := combinedLedger x.opening dep
  let transfer := if fleetTransfer x then x.draw else 0
  -- A qualifying transfer carries its ledger forward. Here it is a whole-fund transfer.
  guard (transfer == 0 || transfer == allFunds.sum)
  let qualified := fleetPurpose x
  let principal := x.purpose == .principal || x.purpose == .principalEquipment
  let normal := if qualified then x.draw else 0
  let insufficient := if principal then normal-allFunds.capital-x.availableBasis else 0
  let take := Listed.charge allFunds (normal-insufficient) true
  let compulsory := staleFleet x+x.determinedExcessAfterCure
  guard (x.draw+compulsory ≤ allFunds.sum && x.agedAfterDraw ≤ allFunds.sum-x.draw)
  let out := (if qualified then insufficient else x.draw-transfer)+compulsory
  let left := netLedger allFunds take
  let charged := Listed.charge left out false
  let recovered := if x.properRestoration then 0 else min x.historicalBasisReductions x.gainOnDisposition
  guard ((charged.capital == 0 || x.capitalTreatmentEstablished) && x.taxableCapital ≤ charged.capital &&
    x.previousNoBenefitGain ≤ charged.gain && x.previousNoBenefitOrdinary ≤ charged.ordinary)
  let taxable : Listed.Ledger := ⟨0,charged.gain-x.previousNoBenefitGain,
    charged.ordinary-x.previousNoBenefitOrdinary+x.taxableCapital+recovered⟩
  let rate := if x.corporation then 2100 else 3700
  let j := if x.corporation then Listed.Jurisdiction.usCorporation else .usPerson
  let due := Listed.take j ⟨taxable,taxable.sum,false,true,x.section1h,rate⟩ false
  let lifo := insufficient > 0 || x.purpose == .research
  let exempt := x.exemptMerchantRecapture || (lifo && compulsory+recovered == 0)
  return ⟨dep,cap,10000*x.stockValue > x.authorizedStockBp*x.totalMarket,x.operatingDeposited,
    take,transfer,insufficient,compulsory,charged,if transfer > 0 then ⟨0,0,0⟩ else netLedger left charged,
    take.ordinary+take.gain,recovered,x.previousNoBenefitGain+x.previousNoBenefitOrdinary,
    due.specialTaxBeforeInterest,if exempt then 0 else x.assessedInterest,lifo⟩
def principalFleet : ConstructionFund :=
  {corporation := false,opening := ⟨1000000,800000,600000⟩,agreedTimely := true,
   operating := 0,operatingDeposited := 0,depreciation := 0,ownerPart := 0,depreciationDeposited := 0,
   purpose := .principal,draw := 2000000,availableBasis := 800000}
theorem fleet_excess_becomes_nonqualified :
    ((settleFleet principalFleet).map (·.specialTaxCents)) = some 74000 ∧
    ((settleFleet principalFleet).map (·.basisReduction)) = some 800000 ∧
    staleFleet {principalFleet with agedAfterDraw := 400000, depositYear := 1999} = 80000 :=
  by decide +kernel

def qualifiedShipFundsRows (x : ConstructionFund) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let d := depositFleet x
  let z := settleFleet x
  let bill (f : FundBill → Nat) := pay z.isSome ((z.map f).getD 0)
  let amt (n : Nat) := pay true n

  List.flatten
    [[[bill (·.cap)],
      [amt x.operating],
      [amt x.depreciation],
      [amt (x.saleBasis+x.dispositionOrdinary)],
      [pay (!x.insurance) x.saleBasis],
      [pay x.insurance x.saleBasis],
      [amt (x.eligibleDividend+x.otherDividend+x.taxableInterest+x.exemptInterest)],
      [amt (x.depreciation-x.ownerPart)],
      [ok x.vesselAgreementQualified],
      [ok x.agreedTimely],
      [countIf (x.authorizedStockBp ≤ 6000) x.authorizedStockBp, ok (z.any (·.restoreStockMix))],
      [ok x.preferredException],
      [bill (·.taxableIncomeReduction)],
      [bill (·.taxableIncomeReduction)],
      [pay x.agreedTimely x.dispositionOrdinary],
      [pay x.agreedTimely (d.gain+x.taxableInterest)],
      [traceIf x.corporation "Compute E&P independently. Omit fund holdings for accumulated earnings tax."],
      [traceIf x.corporation "Compute E&P independently. Omit fund holdings for accumulated earnings tax."],
      [ok x.agreedTimely],
      [amt d.sum],
      [amt d.sum],
      [amt d.capital],
      [amt d.gain],
      [amt d.ordinary],
      [amt d.capital],
      [amt x.depreciationDeposited],
      [amt x.saleBasis],
      [amt (x.eligibleDividend/2)],
      [amt x.exemptInterest],
      [amt d.gain],
      [amt x.gainsOverSixMonths],
      [amt x.lossesOverSixMonths],
      [amt d.ordinary],
      [amt x.operatingDeposited],
      [amt x.shortGains],
      [amt x.shortLosses],
      [amt x.taxableInterest],
      [amt x.dispositionOrdinary],
      [amt (x.eligibleDividend-x.eligibleDividend/2+x.otherDividend)],
      [amt (min x.shortGains x.shortLosses + min x.gainsOverSixMonths x.lossesOverSixMonths)],
      [ok (fleetPurpose x)],
      [ok (x.purpose == .vessel)],
      [ok (x.purpose == .equipment)],
      [ok (x.purpose == .principal || x.purpose == .principalEquipment)],
      [ok x.usEquipmentOrException],
      [pay (x.purpose == .noncompliance) x.draw],
      [bill (·.qualifiedDebit.sum)],
      [bill (·.qualifiedDebit.capital)],
      [bill (·.qualifiedDebit.gain)],
      [bill (·.qualifiedDebit.ordinary)],
      [bill (·.qualifiedDebit.ordinary)],
      [bill (·.qualifiedDebit.gain)],
      [bill (·.basisReduction), bill (·.insufficientBasis)],
      [bill (·.recapture)],
      [bill (·.taxableDebit.sum)],
      [bill (·.taxableDebit.sum)],
      [bill (·.taxableDebit.ordinary)],
      [bill (·.taxableDebit.gain)],
      [bill (·.taxableDebit.capital)],
      [ok (z.any (·.newestFirstException))],
      [bill (·.specialTaxCents)],
      [bill (·.taxableDebit.ordinary)],
      [bill (·.taxableDebit.gain)]],
     List.replicate 3 [bill (·.specialInterest)],
     [[ok (x.exemptMerchantRecapture || z.any (·.newestFirstException))],
      [checkIf (x.assessedInterest > 0) "Jointly prescribed rate"],
      [amt (staleFleet x)],
      [countIf true x.depositYear],
      [amt x.contractedAtClose],
      [amt x.determinedExcessAfterCure],
      [countIf true (max 1987 x.depositYear)]],
     List.replicate 3 [bill (·.specialTaxCents)],
     [[countIf (!x.corporation && x.section1h) 20]],
     List.replicate 3 [bill (·.deduction172)],
     [[checkIf true "§172(b)(2)"],
      [bill (·.transferred)],
      [ok (fleetTransfer x && x.purpose == .transfer381)],
      [ok (fleetTransfer x && x.purpose == .continuingFirm)],
      [checkIf true "46 USC chapter 535"]]]

def marineTaxFundCalcRule (k : String) (x : ConstructionFund) : Option (Resolution FundBill) := do
  guard (["US:7518"].contains k)
  let r ← settleFleet x
  return .onlyWhen true r r

theorem marineTaxFundCalc_exact (k : String) (x : ConstructionFund) (r : FundBill) :
    resolve (marineTaxFundCalcRule k) x = some r ↔ permits (marineTaxFundCalcRule k) x r :=
  prescribed_effect _ _ _

inductive MarineTaxFundQuestion where
  | qualifiedShipFunds (facts : ConstructionFund)
  deriving Repr, ToJson, FromJson

def marineTaxFundPlan : MarineTaxFundQuestion → Plan TradeEffect
  | .qualifiedShipFunds x => ⟨"US:7518",qualifiedShipFundsRows x⟩

abbrev marineTaxFundRule := readPlan marineTaxFundPlan
theorem marineTaxFund_cases (k : String) (x : MarineTaxFundQuestion) (v : Judgments TradeEffect) :
    resolve (marineTaxFundRule k) x = some v ↔ permits (marineTaxFundRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
