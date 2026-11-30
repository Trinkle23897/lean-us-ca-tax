import TaxLaw.ReadingEveryParagraph
import TaxLaw.ChargingCostsByItem
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
inductive RefuelQuestion where
 | refillPort (project : PowerWork)
 deriving ToJson,FromJson,Repr

def stationPlan : RefuelQuestion → Plan VehicleLawEffect
 | .refillPort x =>
   let f := x.medium
   let biz := businessSite x
   let named : Bool := match f with | .approvedGasOrAlcohol .. => true | _ => false
   let electric := f == .electricity
   let limits := infrastructureCredit x
   let valid := limits.isSome
   let figures := limits.getD ⟨0,0,0,[]⟩
   let grant := figures.business38+figures.personalAvailable
   let early := x.startOfConstruction.stamp<20230129
   let increased := early || laborFactor x
   ⟨"US:30C",[
    [clause valid False (.dollars grant),
     clause (¬valid) False .review],
    [clause True False (.instruction "Limit applies per item.")],
    [clause biz False (.dollars 100000)],
    [clause (¬biz) False (.dollars 1000)],
    [clause True False (.passes (eligibleWork x))],
    [clause True False (.passes (x.storesOrDispensesAtPointOfUseOrCharges && x.nonbuildingOriginalUse))],
    [clause True False (.passes (x.owner == .individualHome))],
    [clause True False (.passes (fuel30C f))],
    [clause True False (.passes (named && fuel30C f))],
    [clause True False (.passes (mixedTwo f && minimumBiodiesel f))],
    [clause True False (.passes (mixedTwo f))],
    [clause True False (.passes (minimumBiodiesel f))],
    [clause True False (.passes (electric))],
    [clause True False (.passes (f == .transportation45Z))],
    [clause (electric ∧ x.canDischargeToExternalLoad) False (.instruction "Discharge to an external load alone cannot disqualify the charging station.")],
    [clause True False (.passes (electric && x.electricDrive))],
    [clause True False (.passes (x.canDischargeToExternalLoad))],
    [clause (¬tractPermits x) False (.dollars 0)],
    [clause True False (.passes (tractPermits x))],
    [clause True False (.passes (x.tractLowIncome45De))],
    [clause True False (.passes (!x.urbanMostRecentCensus))],
    [clause True False (.instruction "Use Commerce urban designation on the most recent decennial census.")],
    [clause (biz ∧ valid) False (.dollars figures.business38)],
    [clause (¬biz ∧ valid) False (.dollars figures.personalUsed)],
    [clause (¬biz) False (.dollars x.regularAfterSubpartAAnd27)],
    [clause (¬biz) False (.dollars x.tentativeMinimum)],
    [clause True False (.instruction "Apply basis, special seller and no-double-benefit rules.")],
    [clause valid False (.dollars figures.basisCutByItem.sum)],
    [clause True False (.passes (eligibleSaleC x.owner)),
     clause (eligibleSaleC x.owner) False (.instruction "Qualifying seller is the taxpayer and this is business property. Reduce cost of goods sold.")],
    [clause x.abroad50b1 False (.dollars 0),
     clause valid False (.dollars (x.installationCostNetOfExcludedCosts-x.expensed179))],
    [clause x.electOut False (.dollars 0)],
    [clause x.ceasesQualifyingAfterCredit False (.instruction "Check recapture under rules similar to former §179A(e)(4).")],
    [clause True False (.instruction "Read §179A as it stood immediately before its repeal.")],
    [clause True False (.passes (shorterVehicle x))],
    [clause True False (.passes (bikeSite x))],
    [clause (shorterVehicle x) False (.instruction "§30C(f)(1)(A) refers to absent subsection (a)(2)."),
     clause (bikeSite x) x.useInstructionsForMissingCitation .review],
    [clause True False (.passes (biz))],
    [clause True False (.passes (shorterVehicle x && x.publicRoadNotRail && x.electricDrive))],
    [clause True False (.passes (x.publicRoadNotRail))],
    [clause True False (.passes (shorterVehicle x))],
    [clause True False (.passes (x.electricDrive))],
    [clause biz False (.percentage (if increased then 30 else 6))],
    [clause True False (.passes (x.projectIncludesThisItem))],
    [clause True False (.passes (increased))],
    [clause True False (.passes (early))],
    [clause True False (.passes (laborFactor x))],
    [clause True False (.passes (x.paysPrevailingEveryContractor))],
    [clause True False (.passes (x.wageCures45b7BVerified))],
    [clause True False (.passes (x.apprentices45b8OrExceptions))],
    [clause True False (.instruction "Labor rules require compliance records and reporting as prescribed.")],
    [clause True False (.instruction "Secretary promulgates necessary regulations.")],
    [clause (x.serviceEntry.stamp>20260630) False (.dollars 0)]]⟩
def chargeBike (checkForm : Bool) : PowerWork :=
  {chargeVan true with wheels:=2,useInstructionsForMissingCitation:=checkForm}

theorem motorbike_reference :
   infrastructureCredit (chargeBike false)=none ∧
   (infrastructureCredit (chargeBike true)).map (·.business38) = some 90000 :=
   by decide +kernel

abbrev RefuelQuestionOutcome := Judgments VehicleLawEffect
abbrev portCreditRule := readPlan stationPlan

theorem portCredit_cases (k : String) (x : RefuelQuestion) (v : RefuelQuestionOutcome) :
    resolve (portCreditRule k) x=some v ↔ permits (portCreditRule k) x v :=
  prescribed_effect (portCreditRule k) x v
end TaxLaw.HouseholdCreditsLaw
