import TaxLaw.MarketEntries
import TaxLaw.BondObligations

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

deriving instance Repr, ToJson, FromJson for DrinkTaxes.Bonds, DrinkTaxes.Licensing
inductive PlantRole where
  | dsp | brewery | wine | fuel
  deriving Repr, DecidableEq, ToJson, FromJson
structure BondedSite where
  role : PlantRole
  period : DrinkTaxes.Period
  licensesConfirmed : Bool
  license : DrinkTaxes.Licensing
  bond : DrinkTaxes.Bonds
  plants : Nat := 1
  sameArea : Bool := true
  sameOperatorOrControlled : Bool := true
  adjacentCellar : Bool := false
  adjacentStatutoryConditions : Bool := false
  requiredFace : Nat := 0
  postedFace : Nat := 0
  appointedSuretyRemovedOrInsolvent : Bool := false
  secretaryDemandsRenewal : Bool := false
  yearsSinceRenewal : Nat := 0
  replacementAccepted : Bool := false
  failedImmediateRemovalAndPayment : Bool := false
  disqualifyingHistory : Bool := false
  disapprovalByDelegate : Bool := false
  exportProved : Bool := false
  warehousePremisesApproved : Bool := false
  otherBusinessPermitted : Bool := false
  manufacturerNoticeDemanded : Bool := false
  setupNoticeDemanded : Bool := false
  ownedHeldOrControlledForSpirits : Bool := false
  wineryDesignation : Bool := false
  petroleumGasOrCoal : Bool := false
  annualProofGallons : Nat := 0
  firstOrCorrectedFirstApplication : Bool := false
  applied : California.Date := ⟨2025,1,1⟩
  receiptProved : Bool := false
  noticeDayAndComplete : Option (Nat × Bool) := none
  timelyDenied : Bool := false
  timelyApproved : Bool := false
  exclusiveApprovedFuelWithdrawal : Bool := false
  deriving Repr, ToJson, FromJson

def smallFuelSite (x : BondedSite) :=
  DrinkTaxes.limitedFuel (x.role == .fuel && !x.petroleumGasOrCoal) x.annualProofGallons
def validGroupSites (x : BondedSite) :=
  (x.plants == 1 || (x.sameArea && x.sameOperatorOrControlled)) &&
   (!x.adjacentCellar || (x.sameOperatorOrControlled && x.adjacentStatutoryConditions))
def needsReplacement (x : BondedSite) := x.appointedSuretyRemovedOrInsolvent ||
  x.secretaryDemandsRenewal || (x.role == .brewery && x.yearsSinceRenewal ≥ 4)
def plantSecurity (x : BondedSite) : DrinkTaxes.Bonds :=
  let b := x.bond
  let valid := x.postedFace ≥ x.requiredFace && (!needsReplacement x || x.replacementAccepted)
  {b with
   categoryBeerOrNonindustrialWineOrDistillate :=
     x.role == .brewery || (x.role != .fuel && b.categoryBeerOrNonindustrialWineOrDistillate)
   ordinarySmallPaymentPeriodAfterException := DrinkTaxes.frequency x.period != .twiceMonthly
   furnishedOperation := b.furnishedOperation && valid && validGroupSites x
   approvedUnit := b.approvedUnit && valid && validGroupSites x
   furnishedWithdrawal := b.furnishedWithdrawal && valid
   separateExportCover := b.separateExportCover && valid}

structure SiteAuthorization where
  mayOperate : Bool
  operationCover : Bool
  withdrawalCover : Bool
  exportCover : Bool
  adjacentCoverage : Bool
  bondRequired : Bool
  renewalRequired : Bool
  fuelSmall : Bool
  approvalDeadline : Option California.Date
  automaticPermit : Bool
  fuelFree : Bool
  deriving Repr, DecidableEq, ToJson

def siteAuthorization (x : BondedSite) : SiteAuthorization :=
  let b := plantSecurity x
  let small := smallFuelSite x
  let exemptBond := DrinkTaxes.deemed b || small
  let covered := DrinkTaxes.hasCover b || small
  let clock := if small && x.firstOrCorrectedFirstApplication then
    DrinkTaxes.decisionClock x.receiptProved x.noticeDayAndComplete else none
  let deadline := clock.map fun days => California.Statute.plusDays days x.applied
  let approved := !x.timelyDenied && !x.timelyApproved &&
    deadline.any (fun d => d.stamp < x.period.actionDate.stamp)
  let authorized : Bool := match x.role with
    | .dsp => DrinkTaxes.permit x.license
    | .brewery | .wine => x.license.qualifiedPremises && x.license.registrationAndEveryAddedOperationNotified
    | .fuel => !x.petroleumGasOrCoal && (approved || x.timelyApproved)
  let ready := x.licensesConfirmed && authorized && covered
  let withdrawn := ready && x.role == .fuel && x.exclusiveApprovedFuelWithdrawal
  ⟨ready, covered,DrinkTaxes.withdrawal b || withdrawn,DrinkTaxes.foreignWithdrawal b,
    covered && x.adjacentCellar && validGroupSites x,!exemptBond,!exemptBond && needsReplacement x,
    small,deadline,approved,withdrawn⟩
def statutorySite (x : BondedSite) : Option SiteAuthorization := do
  guard (x.period.actionDate.valid2025 && x.applied.valid && x.plants > 0 &&
    !(x.timelyDenied && x.timelyApproved))
  return siteAuthorization x

def usSecurity : BondedSite :=
  {role := .dsp,period := DrinkTaxes.taxDay 50000 3 3,licensesConfirmed := true,
   license := ⟨true,true,true,true,false,false⟩,bond := ⟨true,false,false,false,false,false,false,true,false⟩}
def brewSecurity := {usSecurity with role := .brewery}
def cellarSecurity := {usSecurity with role := .wine}
def fuelSecurity :=
  {usSecurity with
   role := .fuel, annualProofGallons := 10000, firstOrCorrectedFirstApplication := true,receiptProved := true}
theorem business_size_security_thresholds :
    (siteAuthorization usSecurity).mayOperate &&
    !(siteAuthorization {usSecurity with period := DrinkTaxes.taxDay 50001 3 3}).mayOperate &&
    (siteAuthorization fuelSecurity).automaticPermit &&
    !(siteAuthorization {fuelSecurity with annualProofGallons := 10001}).automaticPermit := by decide +kernel

def equipmentNoticeRows (x : BondedSite) : TradeRows :=


  [[traceIf x.manufacturerNoticeDemanded "Written notice before delivery"],
   [traceIf x.setupNoticeDemanded "Written notice before installation"],
   [checkIf true "5615(2) and 5687"],
   [checkIf true "5601(a)(1) and 5615(1)"]]

def spiritEstablishmentRows (x : BondedSite) : TradeRows :=
  let v := siteAuthorization x
  let dsp := x.role == .dsp
  let ready (ok : Bool) := traceIf ok (if v.mayOperate then "Qualified to operate" else "Authorization incomplete")

  List.flatten
    [List.replicate 6 [ready dsp],
     [[traceIf (dsp && !x.license.subjectToBasicFAA && !x.license.governmentExemptionD2) "Separate permit for uncovered operations"],
      [traceIf x.license.governmentExemptionD2 "Public agency exception"],
      [checkIf true "5601(a)(2)"],
      [checkIf true "5601(a)(3)"]]]

def producerBondRows (x : BondedSite) : TradeRows :=
  let v := siteAuthorization x
  let b := plantSecurity x
  let dsp := x.role == .dsp
  let cover (ok : Bool) := traceIf (ok && v.operationCover) "Operations covered"

  List.flatten
    [[[cover dsp],
      [traceIf (dsp && v.withdrawalCover) "Withdrawal cover"],
      [cover (x.plants == 1)],
      [cover (x.plants == 1)],
      [cover (x.adjacentCellar && v.adjacentCoverage)]],
     List.replicate 3 [cover (x.plants>1 && validGroupSites x)],
     [[traceIf b.furnishedWithdrawal "Withdrawal bond"],
      [cover b.approvedUnit]],
     List.replicate 6 [traceIf v.bondRequired "Secure compliance, taxes, penalties and fines"],
     List.replicate 3 [valueIf v.bondRequired x.requiredFace],
     List.replicate 4 [traceIf (b.furnishedWithdrawal && !b.approvedUnit) "Separate cover replaces operation bond for withdrawal"],
     List.replicate 4 [cover (x.adjacentCellar && v.adjacentCoverage)]]

def exportSecurityRows (x : BondedSite) : TradeRows :=
  let v := siteAuthorization x
  let dsp := x.role == .dsp

  [[traceIf (dsp && v.exportCover) "Export withdrawal supported"],
   [traceIf (dsp && v.exportCover) "Export withdrawal supported"],
   [traceIf x.exportProved "Cancel or credit separate bond, credit operation bond"]]

def replaceSuretyRows (x : BondedSite) : TradeRows :=
  let v := siteAuthorization x

  [[traceIf v.renewalRequired "Require replacement"],
   [traceIf (v.renewalRequired && !x.replacementAccepted && x.failedImmediateRemovalAndPayment) "Collect tax"]]

def securityReferencesRows (x : BondedSite) : TradeRows :=
  let v := siteAuthorization x
  let b := plantSecurity x
  let cover (ok : Bool) := traceIf (ok && v.operationCover) "Operations covered"

  [[cover true],
   [checkIf true "9303 of title 31 , United States Code"],
   [checkIf true "5601(a)(4), 5601(a)(5), 5601(b), and 5615(3)"]]

def coveredSiteRows (x : BondedSite) : TradeRows :=
  let v := siteAuthorization x
  let dsp := x.role == .dsp
  let ready (ok : Bool) := traceIf ok (if v.mayOperate then "Qualified to operate" else "Authorization incomplete")

  List.flatten
    [[[ready dsp],
      [ready dsp],
      [checkIf dsp "Secretary permitted exceptions"],
      [ready (dsp && x.license.qualifiedPremises)],
      [ready (dsp && x.license.qualifiedPremises)]],
     List.replicate 3 [traceIf dsp "Identification, changes and seals subject to official direction"],
     [[ready (dsp && x.warehousePremisesApproved)],
      [ready (dsp && x.warehousePremisesApproved)],
      [ready dsp],
      [traceIf (dsp && x.otherBusinessPermitted) "Additional business authorized"],
      [checkIf true "5552"],
      [checkIf true "5601(a)(6)"],
      [checkIf true "5235"],
      [checkIf true "5601(a)(9)"]]]

def setupRegistrationRows (x : BondedSite) : TradeRows :=


  [[traceIf x.ownedHeldOrControlledForSpirits "Register immediately"],
   [checkIf true "5601(a)(1) and 5615(1)"],
   [checkIf true "5101(a)(2)"]]

def producerSignRows (x : BondedSite) : TradeRows :=
  let dsp := x.role == .dsp

  [[traceIf dsp "Display statutory sign"],
   [checkIf true "5681"]]

def fuelOperatingPermitRows (x : BondedSite) : TradeRows :=
  let v := siteAuthorization x
  let fuel := x.role == .fuel && !x.petroleumGasOrCoal
  let ready (ok : Bool) := traceIf ok (if v.mayOperate then "Qualified to operate" else "Authorization incomplete")

  List.flatten
    [List.replicate 4 [ready fuel],
     [[traceIf fuel "Expedite and encourage"],
      [traceIf fuel "Expedite and encourage"],
      [valueIf (fuel && v.bondRequired) x.requiredFace],
      [traceIf fuel "Expedite and encourage"],
      [traceIf fuel "Waiver excludes this section and payment"],
      [traceIf (fuel && x.firstOrCorrectedFirstApplication) "First application, restart on corrected receipt"],
      [dateIf v.fuelSmall (California.Statute.plusDays 15 x.applied)],
      [traceIf (fuel && x.firstOrCorrectedFirstApplication) "First application, restart on corrected receipt"],
      [dateIf v.approvalDeadline.isSome (v.approvalDeadline.getD x.applied)],
      [traceIf v.automaticPermit "Deemed approved"]],
     List.replicate 3 [traceIf (fuel && x.timelyDenied) "Give reasons without prejudice to new application"],
     [[valueIf v.fuelSmall 0],
      [countIf v.fuelSmall x.annualProofGallons]],
     List.replicate 3 [valueIf (fuel && v.fuelFree) 0],
     [[traceIf x.petroleumGasOrCoal "Excluded source"]]]

def authorizedCellarRows (x : BondedSite) : TradeRows :=
  let v := siteAuthorization x
  let ready (ok : Bool) := traceIf ok (if v.mayOperate then "Qualified to operate" else "Authorization incomplete")

  List.flatten
    [List.replicate 3 [ready (x.role == .wine)],
     [[traceIf (x.role == .wine && v.mayOperate && x.wineryDesignation) "Designated bonded winery"]]]

def brewerBondRows (x : BondedSite) : TradeRows :=
  let v := siteAuthorization x
  let brewery := x.role == .brewery
  let cover (ok : Bool) := traceIf (ok && v.operationCover) "Operations covered"
  let ready (ok : Bool) := traceIf ok (if v.mayOperate then "Qualified to operate" else "Authorization incomplete")

  [[ready brewery],
   [cover brewery, traceIf (brewery && v.renewalRequired) "New bond or four-year continuation"],
   [valueIf (brewery && !v.bondRequired) 0]]

def breweryPremisesRows (x : BondedSite) : TradeRows :=
  let v := siteAuthorization x
  let brewery := x.role == .brewery
  let ready (ok : Bool) := traceIf ok (if v.mayOperate then "Qualified to operate" else "Authorization incomplete")

  [[ready (brewery && x.license.qualifiedPremises)],
   [checkIf true "5052(d)"]]

def breweryCitationsRows (x : BondedSite) : TradeRows :=


  [[checkIf true "5551"],
   [checkIf true "5552"],
   [checkIf true "9303 of title 31 , United States Code"]]

def treasuryBondsRows (x : BondedSite) : TradeRows :=
  let v := siteAuthorization x
  let b := plantSecurity x
  let ready (ok : Bool) := traceIf ok (if v.mayOperate then "Qualified to operate" else "Authorization incomplete")

  List.flatten
    [[[ready true]],
     List.replicate 3 [traceIf x.disqualifyingHistory "May disapprove bond"],
     [[traceIf x.disapprovalByDelegate "Appeal, disposition final"],
      [valueIf (DrinkTaxes.deemed b) 0],
      [valueIf (DrinkTaxes.deemed b) 0]]]

def plantLicenseCalcRule (k : String) (x : BondedSite) : Option (Resolution SiteAuthorization) := do
  guard (["US:5101","US:5171","US:5173","US:5175","US:5176","US:5177","US:5178","US:5179","US:5180","US:5181","US:5351","US:5401","US:5402","US:5403","US:5551"].contains k)
  let r ← statutorySite x
  return .onlyWhen true r r

theorem plantLicenseCalc_exact (k : String) (x : BondedSite) (r : SiteAuthorization) :
    resolve (plantLicenseCalcRule k) x = some r ↔ permits (plantLicenseCalcRule k) x r :=
  prescribed_effect _ _ _

inductive PlantLicenseQuestion where
  | equipmentNotice (facts : BondedSite)
  | spiritEstablishment (facts : BondedSite)
  | producerBond (facts : BondedSite)
  | exportSecurity (facts : BondedSite)
  | replaceSurety (facts : BondedSite)
  | securityReferences (facts : BondedSite)
  | coveredSite (facts : BondedSite)
  | setupRegistration (facts : BondedSite)
  | producerSign (facts : BondedSite)
  | fuelOperatingPermit (facts : BondedSite)
  | authorizedCellar (facts : BondedSite)
  | brewerBond (facts : BondedSite)
  | breweryPremises (facts : BondedSite)
  | breweryCitations (facts : BondedSite)
  | treasuryBonds (facts : BondedSite)
  deriving Repr, ToJson, FromJson

def plantLicensePlan : PlantLicenseQuestion → Plan TradeEffect
  | .equipmentNotice x => ⟨"US:5101",equipmentNoticeRows x⟩
  | .spiritEstablishment x => ⟨"US:5171",spiritEstablishmentRows x⟩
  | .producerBond x => ⟨"US:5173",producerBondRows x⟩
  | .exportSecurity x => ⟨"US:5175",exportSecurityRows x⟩
  | .replaceSurety x => ⟨"US:5176",replaceSuretyRows x⟩
  | .securityReferences x => ⟨"US:5177",securityReferencesRows x⟩
  | .coveredSite x => ⟨"US:5178",coveredSiteRows x⟩
  | .setupRegistration x => ⟨"US:5179",setupRegistrationRows x⟩
  | .producerSign x => ⟨"US:5180",producerSignRows x⟩
  | .fuelOperatingPermit x => ⟨"US:5181",fuelOperatingPermitRows x⟩
  | .authorizedCellar x => ⟨"US:5351",authorizedCellarRows x⟩
  | .brewerBond x => ⟨"US:5401",brewerBondRows x⟩
  | .breweryPremises x => ⟨"US:5402",breweryPremisesRows x⟩
  | .breweryCitations x => ⟨"US:5403",breweryCitationsRows x⟩
  | .treasuryBonds x => ⟨"US:5551",treasuryBondsRows x⟩

abbrev plantLicenseRule := readPlan plantLicensePlan
theorem plantLicense_cases (k : String) (x : PlantLicenseQuestion) (v : Judgments TradeEffect) :
    resolve (plantLicenseRule k) x = some v ↔ permits (plantLicenseRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
