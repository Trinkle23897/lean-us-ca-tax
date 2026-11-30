import TaxLaw.MarketEntries
import TaxLaw.BeverageLiability

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

deriving instance Repr, ToJson, FromJson for DrinkTaxes.Owner, DrinkTaxes.Lost, DrinkTaxes.Loss

inductive SpiritPurpose where
  | held | transferred5212 | taxDetermined
  | denaturedExport | chemical | industrial | government | education | lab | hospital | clinic | exportOnly | wine
  | manufactureExport | vessel | zone | customs | research | article | fuelPlant | nonbeverage | federal7510
  deriving Repr, DecidableEq, ToJson, FromJson
structure SpiritAccount where
  owner : DrinkTaxes.Owner
  asOf : California.Date
  removal : California.Date
  qualifiedProduction : Bool
  regular : Bool
  purpose : SpiritPurpose
  independentAndAllDivested : Option California.Date := none
  useCompleted : Bool := false
  oldTaxPaid : Bool := false
  authorizedRedistillationAfterGauge : Bool := false
  denaturedOrArticleRecovery : Bool := false
  bulkImportTransfer5232 : Bool := false
  importerRelievedOnTransfer : Bool := false
  proofDegrees : Nat := 0
  illegalRemovalProductionOrImport : Bool := false
  loss : DrinkTaxes.Loss := ⟨false,.other,false,false,false,0,0⟩
  pendingAuthorizedTransitOrResearch : Bool := false
  returnedForApprovedTreatment : Bool := false
  onlyRelabelOrReclose : Bool := false
  receivingPlantClaim : Bool := false
  returnDate : California.Date := ⟨2025,1,1⟩
  claimDate : Option California.Date := none
  returnedTaxCents : Nat := 0
  unreportedProofGallons : Nat := 0
  centsPerProofGallon : Nat := 1350
  originalQuantityAssessment : Bool := false
  originalQuantityCents : Nat := 0
  additionalAllowedLossCents : Nat := 0
  alternativeAccessAssessment : Bool := false
  assessedPackages : Nat := 0
  deriving Repr, ToJson, FromJson

def movementDone (x : SpiritAccount) := x.regular && x.asOf.stamp ≥ x.removal.stamp
def freeSpirit (x : SpiritAccount) := movementDone x &&
  [.denaturedExport,.chemical,.industrial,.government,.education,.lab,.hospital,.clinic,
    .article,.fuelPlant,.federal7510].contains x.purpose
def deferredSpirit (x : SpiritAccount) := movementDone x &&
  [.exportOnly,.wine,.manufactureExport,.vessel,.zone,.customs,.research,.nonbeverage].contains x.purpose
def completedMovement (x : SpiritAccount) := deferredSpirit x && x.useCompleted
def pendingLoss (x : SpiritAccount) :=
  deferredSpirit x && !x.useCompleted && x.pendingAuthorizedTransitOrResearch &&
    [.exportOnly,.manufactureExport,.vessel,.zone,.customs,.research].contains x.purpose
def newSpiritOrigin (x : SpiritAccount) := x.regular && x.authorizedRedistillationAfterGauge
def independentRelease (x : SpiritAccount) : Option California.Date := do
  let d ← x.independentAndAllDivested
  guard (movementDone x)
  if x.purpose == .transferred5212 then
    return if d.stamp > x.removal.stamp then d else x.removal
  guard (deferredSpirit x && d.stamp ≤ x.removal.stamp)
  return x.removal
def inSixMonths (fromDate : California.Date) (filed : Option California.Date) :=
  filed.any fun d => d.valid && d.stamp ≥ fromDate.stamp && d.stamp ≤ (Procedure.months fromDate 6).stamp
structure BondedResult where
  exempt : Bool
  withoutPayment : Bool
  oldLien : Bool
  priorReleaseDate : Option California.Date
  priorPersonLiable : Bool
  withdrawerLiable : Bool
  lossReliefCents : Nat
  returnCreditCents : Nat
  unaccountedCents : Nat
  lossAssessmentCents : Nat
  deriving Repr, DecidableEq, ToJson
def bondedBill (x : SpiritAccount) : BondedResult :=
  let free := freeSpirit x
  let settled := x.oldTaxPaid || newSpiritOrigin x
  let used := completedMovement x
  let done := movementDone x
  let released := independentRelease x
  let lien := !settled && !(x.qualifiedProduction && done &&
    (free || (used && x.purpose != .nonbeverage) || x.purpose == .taxDetermined))
  let responsible := DrinkTaxes.liable x.owner && !settled && !free && !used &&
    !(released.any (fun d => d.stamp ≤ x.asOf.stamp)) &&
    !(x.bulkImportTransfer5232 && done && x.importerRelievedOnTransfer)
  let loss := DrinkTaxes.relieved {x.loss with
    priorToFullPhysicalRemoval := x.loss.priorToFullPhysicalRemoval || pendingLoss x}
  let returned := x.returnedForApprovedTreatment && !x.onlyRelabelOrReclose &&
    x.receivingPlantClaim && inSixMonths x.returnDate x.claimDate
  let assessed := if x.alternativeAccessAssessment then 5*x.assessedPackages*x.centsPerProofGallon
    else if x.originalQuantityAssessment then x.originalQuantityCents-loss-x.additionalAllowedLossCents else 0
  ⟨free,deferredSpirit x,lien,released,responsible,deferredSpirit x && !used && !settled,loss,
    if returned then x.returnedTaxCents else 0,x.unreportedProofGallons*x.centsPerProofGallon,assessed⟩
def bondedPayment (x : SpiritAccount) : Option BondedResult := do
  guard (x.asOf.valid && x.removal.valid && x.returnDate.valid &&
    x.claimDate.all California.Date.valid && x.independentAndAllDivested.all California.Date.valid &&
    !(x.originalQuantityAssessment && x.alternativeAccessAssessment))
  return bondedBill x

def plantTransfer : SpiritAccount :=
  {owner := ⟨true,false,false,0,false,true,false⟩, purpose := .transferred5212,
   asOf := ⟨2025,6,15⟩, removal := ⟨2025,6,12⟩, independentAndAllDivested := some ⟨2025,6,16⟩,
   qualifiedProduction := true, regular := true}
theorem divestment_after_bonded_transfer :
    (bondedBill plantTransfer).priorPersonLiable ∧
    !(bondedBill {plantTransfer with asOf := ⟨2025,6,16⟩}).priorPersonLiable ∧
    (bondedBill {plantTransfer with asOf := ⟨2025,6,16⟩}).oldLien := by decide +kernel

def removalPurposeRows (x : SpiritAccount) : TradeRows :=
  let a := bondedBill x

  [[checkIf x.regular "5214(a)(2) and 5313"],
   [checkIf x.regular "5214(a)(3)"],
   [checkIf x.regular "5232"],
   [checkIf x.regular "5214(a)(1)"],
   [checkIf x.regular "5505(j)"],
   [checkIf x.regular "5373"],
   [checkIf x.regular "5511"],
   [checkIf x.regular "5214(a)(4)"],
   [checkIf x.regular "5214(a)(9)"],
   [checkIf x.regular "19 U.S.C. 1309 "],
   [checkIf x.regular "7510"],
   [checkIf x.regular "19 U.S.C. 81c "],
   [checkIf x.regular "7653(b)"],
   [checkIf x.regular "5214(a)(10)"],
   [checkIf x.regular "5214(a)(6)"],
   [checkIf x.regular "5214(a)(11)"],
   [checkIf x.regular "5008(a)"]]

def spiritLienRows (x : SpiritAccount) : TradeRows :=
  let a := bondedBill x
  let lift (b : Bool) := traceIf (b && !a.oldLien) "Original lien discharged"

  [[traceIf a.oldLien "First lien"],
   [lift x.qualifiedProduction],
   [lift (x.purpose == .taxDetermined)],
   [lift (freeSpirit x)],
   [lift (completedMovement x)],
   [lift (newSpiritOrigin x)]]

def distillerPersonRows (x : SpiritAccount) : TradeRows :=
  let a := bondedBill x
  let liable (b : Bool) := traceIf (b && a.priorPersonLiable) "Taxpayer responsible"

  [[liable x.owner.importerOrProducer],
   [liable x.owner.proprietorPossessorOrInterested],
   [traceIf (DrinkTaxes.protectedOwner x.owner) "Stock alone insufficient"],
   [liable x.owner.bondedCustodianOrInTransitTo],
   [dateIf a.priorReleaseDate.isSome (a.priorReleaseDate.getD x.asOf)],
   [traceIf (freeSpirit x) "Prior liability ends"],
   [traceIf a.withdrawerLiable "Withdrawing person liable"],
   [traceIf (completedMovement x) "Withdrawal liability ends"],
   [checkIf true "5173"],
   [checkIf true "5223"],
   [checkIf true "5001(a)(5) and (6)"],
   [checkIf true "5001(a)(4)"],
   [checkIf true "5391"],
   [checkIf true "5043(a)(1)(A)"]]

def removalAssessmentRows (x : SpiritAccount) : TradeRows :=
  let a := bondedBill x

  List.flatten
    [[[dateIf (x.purpose == .taxDetermined) x.removal],
      [ratioIf true a.unaccountedCents 100],
      [ratioIf x.originalQuantityAssessment a.lossAssessmentCents 100],
      [ratioIf x.alternativeAccessAssessment a.lossAssessmentCents 100],
      [ratioIf x.originalQuantityAssessment a.lossAssessmentCents 100]],
     List.replicate 3 [traceIf x.illegalRemovalProductionOrImport "Immediately due"],
     [[checkIf x.regular "Withdrawal rules"]]]

def spiritShortageRows (x : SpiritAccount) : TradeRows :=
  let a := bondedBill x
  let lost (b : Bool) := ratioIf b a.lossReliefCents 100
  let returned := ratioIf x.returnedForApprovedTreatment a.returnCreditCents 100

  List.flatten
    [[[lost true],
      [lost (x.loss.type == .theft)],
      [lost (x.loss.type == .voluntary)],
      [lost (x.loss.type == .unexplainedBottled)]],
     List.replicate 4 [lost true],
     [[lost (x.loss.type == .voluntary)],
      [returned],
      [dateIf x.returnedForApprovedTreatment (Procedure.months x.returnDate 6)],
      [lost (pendingLoss x)],
      [lost (x.purpose == .exportOnly && pendingLoss x)],
      [lost (x.purpose == .manufactureExport && pendingLoss x)],
      [lost (x.purpose == .vessel && pendingLoss x)],
      [lost (x.purpose == .zone && pendingLoss x)],
      [lost (x.purpose == .customs && pendingLoss x)],
      [lost (x.purpose == .research && pendingLoss x)],
      [traceIf (a.lossReliefCents>0) "Subchapter penalty provisions"],
      [checkIf (x.purpose == .wine) "5373(b)(3)"]]]

def withdrawalClassRows (x : SpiritAccount) : TradeRows :=
  let a := bondedBill x
  let movement (p : SpiritPurpose) := traceIf (x.purpose == p && (a.exempt || a.withoutPayment)) (if a.exempt then "Free of tax" else "Without payment")

  [[traceIf (a.exempt || a.withoutPayment) "Authorized withdrawal"],
   [traceIf (a.exempt && [.denaturedExport,.chemical,.industrial].contains x.purpose) "Qualified denaturation"],
   [movement .denaturedExport],
   [movement .chemical],
   [movement .industrial],
   [movement .government],
   [traceIf (a.exempt && [.education,.lab,.hospital,.clinic].contains x.purpose) "Qualified nonbeverage use"],
   [movement .education],
   [movement .lab],
   [movement .hospital],
   [movement .clinic],
   [movement .exportOnly],
   [movement .wine],
   [movement .manufactureExport],
   [movement .vessel],
   [movement .zone],
   [movement .customs],
   [movement .research],
   [movement .article],
   [movement .fuelPlant],
   [movement .nonbeverage],
   [traceIf false "2020 provision"],
   [checkIf true "5241 and 5242"],
   [checkIf true "5271"],
   [checkIf true "19 U.S.C. 1309 "],
   [checkIf true "19 U.S.C. 1311 "],
   [checkIf true "19 U.S.C. 81c "],
   [checkIf true "7510"],
   [checkIf true "5373(c)"],
   [checkIf true "5066"]]

def bondedReturnRows (x : SpiritAccount) : TradeRows :=
  let a := bondedBill x
  let returned := ratioIf x.returnedForApprovedTreatment a.returnCreditCents 100

  [[traceIf x.returnedForApprovedTreatment "Resume bonded status"],
   [traceIf x.returnedForApprovedTreatment "Resume bonded status"],
   [valueIf x.onlyRelabelOrReclose 0],
   [returned]]

def subsequentGaugeRows (x : SpiritAccount) : TradeRows :=
  let a := bondedBill x

  [[traceIf (newSpiritOrigin x) "Redistiller is producer"],
   [traceIf (newSpiritOrigin x && (a.withoutPayment || a.exempt)) "Authorized return"],
   [traceIf (x.denaturedOrArticleRecovery && newSpiritOrigin x) "Restricted withdrawals"],
   [traceIf (x.denaturedOrArticleRecovery && newSpiritOrigin x) "Restricted withdrawals"],
   [traceIf (newSpiritOrigin x) "Old liability, bond and lien extinguished. Label rules continue"]]

def bulkSpiritImportRows (x : SpiritAccount) : TradeRows :=


  [[traceIf x.bulkImportTransfer5232 "Domestic treatment, proprietor substitutes for importer on customs release"],
   [traceIf x.bulkImportTransfer5232 "Domestic treatment, proprietor substitutes for importer on customs release"],
   [traceIf (x.bulkImportTransfer5232 && x.proofDegrees<185) "Restricted treatment"],
   [traceIf x.bulkImportTransfer5232 "Domestic treatment, proprietor substitutes for importer on customs release"]]

def bondedSpiritsCalcRule (k : String) (x : SpiritAccount) : Option (Resolution BondedResult) := do
  guard (["US:5003","US:5004","US:5005","US:5006","US:5008","US:5214","US:5215","US:5223","US:5232"].contains k)
  let r ← bondedPayment x
  return .onlyWhen true r r

theorem bondedSpiritsCalc_exact (k : String) (x : SpiritAccount) (r : BondedResult) :
    resolve (bondedSpiritsCalcRule k) x = some r ↔ permits (bondedSpiritsCalcRule k) x r :=
  prescribed_effect _ _ _

inductive BondedSpiritsQuestion where
  | removalPurpose (facts : SpiritAccount)
  | spiritLien (facts : SpiritAccount)
  | distillerPerson (facts : SpiritAccount)
  | removalAssessment (facts : SpiritAccount)
  | spiritShortage (facts : SpiritAccount)
  | withdrawalClass (facts : SpiritAccount)
  | bondedReturn (facts : SpiritAccount)
  | subsequentGauge (facts : SpiritAccount)
  | bulkSpiritImport (facts : SpiritAccount)
  deriving Repr, ToJson, FromJson

def bondedSpiritsPlan : BondedSpiritsQuestion → Plan TradeEffect
  | .removalPurpose x => ⟨"US:5003",removalPurposeRows x⟩
  | .spiritLien x => ⟨"US:5004",spiritLienRows x⟩
  | .distillerPerson x => ⟨"US:5005",distillerPersonRows x⟩
  | .removalAssessment x => ⟨"US:5006",removalAssessmentRows x⟩
  | .spiritShortage x => ⟨"US:5008",spiritShortageRows x⟩
  | .withdrawalClass x => ⟨"US:5214",withdrawalClassRows x⟩
  | .bondedReturn x => ⟨"US:5215",bondedReturnRows x⟩
  | .subsequentGauge x => ⟨"US:5223",subsequentGaugeRows x⟩
  | .bulkSpiritImport x => ⟨"US:5232",bulkSpiritImportRows x⟩

abbrev bondedSpiritsRule := readPlan bondedSpiritsPlan
theorem bondedSpirits_cases (k : String) (x : BondedSpiritsQuestion) (v : Judgments TradeEffect) :
    resolve (bondedSpiritsRule k) x = some v ↔ permits (bondedSpiritsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
