import TaxLaw.MarketEntries
import TaxLaw.DrawbackClaims

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure DrinkExport where
  entryDay : California.Date
  taxPaidOrDeterminedCents : Nat
  actualExport : Bool := false
  manufacturerWaivesErroneousCollection : Bool := false
  spirits : Bool := true
  wine : Bool := false
  packagedUS : Bool := false
  markedClaimByBottler : Bool := false
  nonconformingImportedCustomsReturn : Bool := false
  destroyedUnderCustoms : Bool := false
  diplomaticBondEntry : Bool := false
  bottled5214 : Bool := false
  entitledUser : Bool := false
  withdrawnDomestic : Bool := false
  prohibitedDisposition : Bool := false
  tax5001OnUnauthorizedCents : Nat := 0
  evidenceAndDispositionConfirmed : Bool := true
  deriving Repr, ToJson, FromJson
structure BorderRefund where
  deemedExport : Bool
  drawbackCents : Nat
  americanGoodsReturned : Bool
  misuseTaxCents : Nat
  deriving Repr, DecidableEq, ToJson
def exportDisposition (x : DrinkExport) : BorderRefund :=
  let deemed := x.spirits && x.diplomaticBondEntry && (x.bottled5214 || x.markedClaimByBottler)
  let exported := x.actualExport || deemed
  let localExemption := x.packagedUS && (x.wine || (x.spirits && x.markedClaimByBottler))
  let claim := (exported && (x.manufacturerWaivesErroneousCollection || localExemption)) ||
    (x.nonconformingImportedCustomsReturn && (x.actualExport || x.destroyedUnderCustoms))
  ⟨deemed,if claim then x.taxPaidOrDeterminedCents else 0,
   deemed && x.withdrawnDomestic && !x.entitledUser,if x.prohibitedDisposition then x.tax5001OnUnauthorizedCents else 0⟩
inductive ExciseClaim where
  | border (q : DrinkExport)
  | damage (q : DrinkTaxes.DamageClaim)
  | food (q : DrinkTaxes.Drawback)
  deriving Repr, ToJson, FromJson
inductive ExcisePayment where
  | border (tax : BorderRefund)
  | damage (tax : DrinkTaxes.ReliefClaim)
  | food (tax : DrinkTaxes.TwoClaims)
  deriving Repr, DecidableEq, ToJson
def beverageClaim : ExciseClaim → Option ExcisePayment
  | .border x => if x.entryDay.valid2025 && !(x.wine && x.spirits) && x.evidenceAndDispositionConfirmed then
      some (.border (exportDisposition x)) else none
  | .damage x => (DrinkTaxes.lossSupport x).toOption.map ExcisePayment.damage
  | .food x => (DrinkTaxes.bothClaims x).toOption.map ExcisePayment.food
def embassyUse : DrinkExport :=
  {entryDay := ⟨2025,10,27⟩,taxPaidOrDeterminedCents := 90500,
   packagedUS := true,diplomaticBondEntry := true,markedClaimByBottler := true,entitledUser := true}
theorem bonded_export_and_declared_casualty :
    (exportDisposition embassyUse).drawbackCents = 90500 ∧
    (DrinkTaxes.payClaim (DrinkTaxes.floods false true 24999)).supervisedDestructionAfterPayment ∧
    (DrinkTaxes.payClaim (DrinkTaxes.floods true true 24999)).supervisedDestructionBeforePayment := by decide +kernel

def taxExportReturnsRows (x : DrinkExport) : TradeRows :=
  let v := exportDisposition x
  let refund (b : Bool) := ratioIf b v.drawbackCents 100

  [[refund x.manufacturerWaivesErroneousCollection],
   [refund (x.packagedUS && (x.wine || (x.spirits && x.markedClaimByBottler)))],
   [refund x.nonconformingImportedCustomsReturn],
   [refund (x.nonconformingImportedCustomsReturn && x.destroyedUnderCustoms)]]

def beverageDisasterRows (x : DrinkTaxes.DamageClaim) : TradeRows :=
  let v := DrinkTaxes.payClaim x
  let major := DrinkTaxes.disaster x
  let bev := !x.tobaccoOrPapersOrTubesInsteadOfBeverage
  let credit (b : Bool) := ratioIf b v.noInterestCents 100

  List.flatten
    [[[credit bev],
      [credit (bev && x.cause == .coveredDisaster)],
      [credit (bev && x.cause == .maliciousDamageNotTheft)],
      [credit bev],
      [credit bev],
      [dateIf bev (DrinkTaxes.expiry x)]],
     List.replicate 3 [credit (bev && x.locationAndProofVerified && !x.insuredOrIndemnifiedForTax)],
     [[valueIf (bev && !major && x.taxPaidOrDeterminedAndDutyPaidCents<25000) 0],
      [credit (bev && major)],
      [credit (bev && major)],
      [dateIf (bev && major) (DrinkTaxes.expiry x)],
      [checkIf bev "Prescribed claim"],
      [traceIf v.supervisedDestructionAfterPayment "Supervised destruction after payment"],
      [valueIf (bev && x.puertoRicoManufacturedDrink) 0],
      [traceIf bev "Administrative law and penalties"]]]

def diplomaticEntryRows (x : DrinkExport) : TradeRows :=
  let v := exportDisposition x

  [[traceIf (x.diplomaticBondEntry && x.bottled5214) "Pending privileged withdrawal"],
   [traceIf (x.diplomaticBondEntry && x.markedClaimByBottler) "Entry of specially marked spirits"],
   [dateIf v.deemedExport x.entryDay],
   [valueIf (v.deemedExport && x.entitledUser && !x.prohibitedDisposition) 0],
   [traceIf v.americanGoodsReturned "Domestic withdrawal as exported and returned"],
   [ratioIf x.prohibitedDisposition v.misuseTaxCents 100]]

def flavorDeductionRows (x : DrinkTaxes.Drawback) : TradeRows :=


  [[ratioIf x.requirementsSatisfiedOrTreasurySatisfiedOfActualUse (DrinkTaxes.federalCredit x) 100],
   [dateIf true (DrinkTaxes.quarterDue x.periodEndQuarter), countIf true (if x.validMonthlyElection then 1 else 3)],
   [ratioIf x.requirementsSatisfiedOrTreasurySatisfiedOfActualUse (DrinkTaxes.federalCredit x) 100],
   [ratioIf true (x.failuresWithoutReasonableCause*100000 : Nat) 100],
   [ratioIf true (DrinkTaxes.technicalPenalty x) 100],
   [traceIf (DrinkTaxes.technicalPenalty x > 0) "Assess under 6665(a)"]]

def leafDisasterRows (x : DrinkTaxes.DamageClaim) : TradeRows :=
  let v := DrinkTaxes.payClaim x
  let major := DrinkTaxes.disaster x
  let bev := !x.tobaccoOrPapersOrTubesInsteadOfBeverage
  let credit (b : Bool) := ratioIf b v.noInterestCents 100

  List.flatten
    [[[credit (!bev && major)],
      [credit (!bev && major)],
      [dateIf (!bev && major) (DrinkTaxes.expiry x)]],
     List.replicate 4 [credit (!bev && major)],
     [[traceIf v.supervisedDestructionBeforePayment "Supervised destruction before payment"],
      [traceIf (!bev && major) "Administrative law and penalties"]]]

def beverageRecoveryCalcRule (k : String) (x : ExciseClaim) : Option (Resolution ExcisePayment) := do
  let ok : Bool := match x with
    | .border _ => k == "US:5062" || k == "US:5066"
    | .damage v => k == (if v.tobaccoOrPapersOrTubesInsteadOfBeverage then "US:5708" else "US:5064")
    | .food _ => k == "US:5114"
  guard ok
  let r ← beverageClaim x
  return .onlyWhen true r r

theorem beverageRecoveryCalc_exact (k : String) (x : ExciseClaim) (r : ExcisePayment) :
    resolve (beverageRecoveryCalcRule k) x = some r ↔ permits (beverageRecoveryCalcRule k) x r :=
  prescribed_effect _ _ _

inductive BeverageRecoveryQuestion where
  | taxExportReturns (facts : DrinkExport)
  | beverageDisaster (facts : DrinkTaxes.DamageClaim)
  | diplomaticEntry (facts : DrinkExport)
  | flavorDeduction (facts : DrinkTaxes.Drawback)
  | leafDisaster (facts : DrinkTaxes.DamageClaim)
  deriving Repr, ToJson, FromJson

def beverageRecoveryPlan : BeverageRecoveryQuestion → Plan TradeEffect
  | .taxExportReturns x => ⟨"US:5062",taxExportReturnsRows x⟩
  | .beverageDisaster x => ⟨"US:5064",beverageDisasterRows x⟩
  | .diplomaticEntry x => ⟨"US:5066",diplomaticEntryRows x⟩
  | .flavorDeduction x => ⟨"US:5114",flavorDeductionRows x⟩
  | .leafDisaster x => ⟨"US:5708",leafDisasterRows x⟩

abbrev beverageRecoveryRule := readPlan beverageRecoveryPlan
theorem beverageRecovery_cases (k : String) (x : BeverageRecoveryQuestion) (v : Judgments TradeEffect) :
    resolve (beverageRecoveryRule k) x = some v ↔ permits (beverageRecoveryRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
