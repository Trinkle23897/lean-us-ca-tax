import TaxLaw.MarketEntries
import TaxLaw.BondWithdrawals

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure IndustrialSpirits where
  removal : AlcoholLaw.Withdrawal
  applying : Bool := false
  noticeAndHearingOpportunity : Bool := false
  heard : Bool := false
  unauthorizedExemption : Bool := false
  unfitApplicant : Bool := false
  inadequateRevenueProtection : Bool := false
  falseApplication : Bool := false
  materialOmission : Bool := false
  badFaith : Bool := false
  violatedTerms : Bool := false
  disqualifyingOffense : Bool := false
  needNoLongerWarranted : Bool := false
  unauthorizedArticle : Bool := false
  monthsInactive : Nat := 0
  expiredSurrenderedSuspendedOrRevoked : Bool := false
  changesAffectTerms : Bool := false
  productionWithSpecialSpirits : Bool := false
  disallowedHumanUse : Bool := false
  disallowedBeverage : Bool := false
  authorizedRecovery : Bool := false
  orderedDispositionReport : Bool := false
  approvedInstitutionResearch : Bool := false
  approvedLimitedExperiment : Bool := false
  puertoRico : Bool := false
  prConsent : Bool := false
  virginIslands : Bool := false
  specifiedShipment : Bool := false
  withdrawnUnderLocalAuthorityOnly : Bool := false
  claimingTaxFreeImport : Bool := false
  enforcementCosts : Nat := 0
  vinegarPlant : Bool := false
  vinegarPermission : Bool := false
  productionViolates5501 : Bool := false
  removed : Bool := false
  proofSpiritsBps : Nat := 0
  otherwiseAssessedCents : Nat := 0
  lawfulFruitProductAndRecords : Bool := false
  unavoidableAmount : Bool := false
  unfitBeforeRemoval : Bool := false
  transferredFor5382Wine : Bool := false
  alcoholBps : Nat := 0
  deriving Repr, ToJson, FromJson
structure UseOutcome where
  mayRefuse : Bool
  mayRevoke : Bool
  active : Bool
  withdrawal : AlcoholLaw.Duties
  territoryFree : Bool
  immediateVinegarTax : Bool
  fruitRelief : Bool
  deriving Repr, DecidableEq, ToJson
def activePermit (x : IndustrialSpirits) :=
  x.removal.effectivePermitWhenRequired && !x.expiredSurrenderedSuspendedOrRevoked
def updatedPermit (x : IndustrialSpirits) : AlcoholLaw.Withdrawal :=
  {x.removal with
   effectivePermitWhenRequired := activePermit x
   statutoryUseAndRecipientQualified := x.removal.statutoryUseAndRecipientQualified &&
     !x.disallowedHumanUse && !x.disallowedBeverage}
def industrialTerms (x : IndustrialSpirits) : UseOutcome :=
  let w := updatedPermit x
  let need := AlcoholLaw.requiresPermit w
  let defects := x.falseApplication || x.materialOmission
  let refuse := x.applying && x.noticeAndHearingOpportunity &&
    (defects || x.unfitApplicant || x.unauthorizedExemption || x.inadequateRevenueProtection)
  let suspend := activePermit x && x.heard && (defects || x.badFaith || x.violatedTerms ||
    x.disqualifyingOffense || x.needNoLongerWarranted || x.unauthorizedArticle || x.monthsInactive > 24)
  let territories := x.specifiedShipment &&
    (x.virginIslands || (x.puertoRico && x.prConsent && !x.withdrawnUnderLocalAuthorityOnly))
  let due := x.vinegarPlant && (x.productionViolates5501 || (x.removed && x.proofSpiritsBps>200))
  let exception := x.lawfulFruitProductAndRecords && x.unavoidableAmount &&
    (x.unfitBeforeRemoval || (x.transferredFor5382Wine && x.alcoholBps≤2400))
  ⟨refuse,suspend,activePermit x,⟨need,AlcoholLaw.requiresUserBond w,need,AlcoholLaw.treatment w⟩,
   territories,due,exception⟩
def licensedUse (x : IndustrialSpirits) : Option UseOutcome := do
  guard ((AlcoholLaw.duties (updatedPermit x)).toOption.isSome && !(x.puertoRico && x.virginIslands))
  return industrialTerms x
def facilityPermit : IndustrialSpirits :=
  {removal := AlcoholLaw.onRemoval .nonprofitOrResearchNonbeverage true,heard := true,monthsInactive := 24}
theorem inactivity_allows_but_does_not_revoke :
    !(industrialTerms facilityPermit).mayRevoke &&
    (industrialTerms {facilityPermit with monthsInactive := 25}).mayRevoke &&
    (industrialTerms {facilityPermit with monthsInactive := 25}).active := by decide +kernel

def userLicensingRows (x : IndustrialSpirits) : TradeRows :=
  let v := industrialTerms x
  let permit := v.withdrawal.userPermit
  let deny (b : Bool) := traceIf (b && v.mayRefuse) "Ground for denial"
  let revoke (b : Bool) := traceIf (b && v.mayRevoke) "Ground for revocation"

  List.flatten
    [List.replicate 6 [traceIf permit "Written permit with specified scope"],
     [[traceIf v.mayRefuse "Denial authorized"],
      [deny x.unauthorizedExemption],
      [deny x.unfitApplicant],
      [deny (x.materialOmission || x.falseApplication)],
      [deny x.inadequateRevenueProtection],
      [traceIf x.changesAffectTerms "Notice and amended application as required"],
      [traceIf v.mayRevoke "Suspension or revocation authorized"],
      [revoke x.badFaith],
      [revoke x.violatedTerms],
      [revoke x.falseApplication],
      [revoke x.materialOmission],
      [revoke x.disqualifyingOffense],
      [revoke x.needNoLongerWarranted],
      [revoke x.unauthorizedArticle],
      [revoke (x.monthsInactive>24)],
      [traceIf v.mayRevoke "Suspension or revocation authorized"],
      [traceIf v.active "Post active permit for inspection"],
      [traceIf v.active "Post active permit for inspection"],
      [checkIf permit "Issuance and appeals by regulation"]]]

def useSecurityRows (x : IndustrialSpirits) : TradeRows :=
  let v := industrialTerms x

  [[traceIf v.withdrawal.userBond "Separate security required"],
   [valueIf x.removal.publicEligible5272b 0]]

def authorizedArticlesRows (x : IndustrialSpirits) : TradeRows :=
  let prohibit (b : Bool) := traceIf b "Prohibited"

  [[traceIf x.productionWithSpecialSpirits "Required information and analysis"],
   [prohibit x.disallowedHumanUse],
   [prohibit x.disallowedHumanUse],
   [traceIf x.authorizedRecovery "Reuse only in authorized production"],
   [prohibit x.disallowedBeverage],
   [checkIf true "5607"],
   [checkIf true "5001(a)(5)"],
   [checkIf true "5002(a)(14)"]]

def dispositionReportsRows (x : IndustrialSpirits) : TradeRows :=


  [[traceIf x.orderedDispositionReport "Recipient, quantities, retention and inspection"],
   [checkIf true "5002(a)(8)"],
   [checkIf true "5002(a)(14)"],
   [checkIf true "5605"]]

def institutionExperimentRows (x : IndustrialSpirits) : TradeRows :=


  List.flatten
    [[[traceIf x.approvedInstitutionResearch "Necessary quantities without payment for research only"]],
     List.replicate 4 [traceIf x.approvedLimitedExperiment "Approved experimental plant for specified duration"],
     [[traceIf (x.approvedInstitutionResearch || x.approvedLimitedExperiment) "Waivers exclude section and tax on removal"]]]

def territoryAlcoholRows (x : IndustrialSpirits) : TradeRows :=
  let v := industrialTerms x
  let prohibit (b : Bool) := traceIf b "Prohibited"

  List.flatten
    [[[checkIf x.puertoRico "Legislative consent"]],
     List.replicate 6 [valueIf (v.territoryFree && x.puertoRico) 0],
     [[prohibit (x.puertoRico && x.withdrawnUnderLocalAuthorityOnly && x.claimingTaxFreeImport)],
      [valueIf (x.puertoRico && x.prConsent) x.enforcementCosts]],
     List.replicate 6 [valueIf (v.territoryFree && x.virginIslands) 0],
     [[valueIf x.virginIslands x.enforcementCosts],
      [traceIf x.virginIslands "Treasury may delegate permits"]]]

def vinegarRegistrationRows (x : IndustrialSpirits) : TradeRows :=
  let vinegar := x.vinegarPlant

  [[traceIf vinegar "Apply, disclose changes and receive approval"],
   [traceIf vinegar "Apply, disclose changes and receive approval"]]

def vinegarOperationRows (x : IndustrialSpirits) : TradeRows :=
  let prohibit (b : Bool) := traceIf b "Prohibited"
  let vinegar := x.vinegarPlant

  [[traceIf (vinegar && x.vinegarPermission) "Qualified operation"],
   [prohibit (vinegar && x.removed && x.proofSpiritsBps>200)],
   [traceIf vinegar "Keep records and returns"]]

def vinegarTaxRows (x : IndustrialSpirits) : TradeRows :=
  let v := industrialTerms x
  let vinegar := x.vinegarPlant

  [[ratioIf v.immediateVinegarTax x.otherwiseAssessedCents 100],
   [traceIf vinegar "5178 premises"],
   [traceIf vinegar "5203 inspection"],
   [traceIf vinegar "5179 equipment"],
   [traceIf vinegar "5552 installations"],
   [traceIf vinegar "5553 officers"],
   [traceIf vinegar "5555(b) records"],
   [traceIf vinegar "5556 regulations"],
   [traceIf vinegar "Listed penalties and forfeitures"],
   [traceIf vinegar "Limited chapter application"]]

def fruitExceptionRows (x : IndustrialSpirits) : TradeRows :=
  let v := industrialTerms x

  List.flatten
    [[[traceIf v.fruitRelief "Retain 5178(a)(2)(C), 5179, 5203(b) through (d), 5552"]],
     List.replicate 3 [valueIf v.fruitRelief 0]]

def industrialExciseCalcRule (k : String) (x : IndustrialSpirits) : Option (Resolution UseOutcome) := do
  guard (["US:5271","US:5272","US:5273","US:5291","US:5312","US:5314","US:5502","US:5504","US:5505","US:5511"].contains k)
  let r ← licensedUse x
  return .onlyWhen true r r

theorem industrialExciseCalc_exact (k : String) (x : IndustrialSpirits) (r : UseOutcome) :
    resolve (industrialExciseCalcRule k) x = some r ↔ permits (industrialExciseCalcRule k) x r :=
  prescribed_effect _ _ _

inductive IndustrialExciseQuestion where
  | userLicensing (facts : IndustrialSpirits)
  | useSecurity (facts : IndustrialSpirits)
  | authorizedArticles (facts : IndustrialSpirits)
  | dispositionReports (facts : IndustrialSpirits)
  | institutionExperiment (facts : IndustrialSpirits)
  | territoryAlcohol (facts : IndustrialSpirits)
  | vinegarRegistration (facts : IndustrialSpirits)
  | vinegarOperation (facts : IndustrialSpirits)
  | vinegarTax (facts : IndustrialSpirits)
  | fruitException (facts : IndustrialSpirits)
  deriving Repr, ToJson, FromJson

def industrialExcisePlan : IndustrialExciseQuestion → Plan TradeEffect
  | .userLicensing x => ⟨"US:5271",userLicensingRows x⟩
  | .useSecurity x => ⟨"US:5272",useSecurityRows x⟩
  | .authorizedArticles x => ⟨"US:5273",authorizedArticlesRows x⟩
  | .dispositionReports x => ⟨"US:5291",dispositionReportsRows x⟩
  | .institutionExperiment x => ⟨"US:5312",institutionExperimentRows x⟩
  | .territoryAlcohol x => ⟨"US:5314",territoryAlcoholRows x⟩
  | .vinegarRegistration x => ⟨"US:5502",vinegarRegistrationRows x⟩
  | .vinegarOperation x => ⟨"US:5504",vinegarOperationRows x⟩
  | .vinegarTax x => ⟨"US:5505",vinegarTaxRows x⟩
  | .fruitException x => ⟨"US:5511",fruitExceptionRows x⟩

abbrev industrialExciseRule := readPlan industrialExcisePlan
theorem industrialExcise_cases (k : String) (x : IndustrialExciseQuestion) (v : Judgments TradeEffect) :
    resolve (industrialExciseRule k) x = some v ↔ permits (industrialExciseRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
