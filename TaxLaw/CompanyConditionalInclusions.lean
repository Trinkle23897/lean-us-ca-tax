import TaxLaw.CompanyBusinessTests
import TaxLaw.WaterAndConstructionGrants
import TaxLaw.DeathBenefits
import TaxLaw.DebtorLevel
import TaxLaw.DebtReturn

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
def treatyCarriageRows (x : NonDomestic.Vessel) : List Finding :=
  let r := CompanyGroupLaw.interstateOperation x
  let a := r.isSome && x.foreignCountryCorporation
  [optionalAmount (r.map (·.stateIncomeExempt)),
   instructionIf (a && x.vehicleRegisteredOrDocumentedInThatCountry) "Vehicle is documented in country of organization.",
   instructionIf (a && x.equivalentTreatyBasedNationalExemption) "National treaty exemption is reciprocal.",
   instructionIf (a && x.noSubnationalIncomeTaxOnEquivalentUSCarrier) "No subnational tax on corresponding US operation."]
def localCarriageRows (x : NonDomestic.Vessel) : List Finding :=
  let p := CompanyGroupLaw.interstateOperation x
  [instructionIf (p.any (·.localCollectionForbiddenOnThatStateIncome)) "Bar local collection of taxes measured by this income.",
   instructionIf true "This section grants no local power to tax income or profits."]
def historicUtilityCapital (x : CompanyGroupLaw.ConstructionAid) : List Finding :=
  let a := CompanyGroupLaw.aided x
  let r := CompanyGroupLaw.oldTreatment x
  let yes := fun p => instructionIf (r.isSome && p)
  let special := r.any Prod.snd
  let amount := fun p => amountIf (r.isSome && p) a.amount
  let spent := amountIf r.isSome a.timelyDocumentedMotivating1231Spending
  [optionalAmount (r.map Prod.fst),amount special,amount a.qualifyingNonConnectionAid,
   yes a.propertyAlreadyQualifiedFacility "Qualifying contributed facility needs no further expenditure.",
   yes a.notInRateBase "Outside utility rate base.",spent,spent,
   yes special "Any required spending was the purpose of the contribution.",
   ratioIf r.isSome a.qualifyingUseBP 10000,countIf r.isSome (a.year+2),
   yes (special && !a.propertyAlreadyQualifiedFacility) "Accurate records by project and contribution year.",
   amount special,yes x.customerConnectionOrStartStop "Connection and start/stop service charges are outside the special aid rule.",
   amount (special && x.federalRecoveryUnder87_09_026),ratioIf true 8 10,
   yes a.requiredPublicUtility "Regulated utility under §7701(a)(33) required to serve the public.",
   amountIf special 0 ++ yes special "Zero adjusted basis. No credit or deduction for aid-funded expenditure.",
   countIf r.isSome a.year ++ instructionIf (a.year ≥ 1992) "Historic aid rule ends with contributions made before January 1, 1992."]
def businessDeathRows (x : Proceeds.Death) : List Finding :=
  let ok := Proceeds.complete x
  let y := Proceeds.proceeds .corporateCA x
  [amountIf ok y.excluded ++ amountIf ok (y.notExcluded+y.interestIncome) ++
      reviewIf (!ok) "Verify policy history, issuance date, death and receipts.",
   amountIf (ok && x.earlyFlexible) (if Proceeds.test x then x.lifeProceeds else 0),
   amountIf (ok && y.employerApplies) y.employerCeiling,
   dateIf (ok && y.employerApplies) x.owner.effectiveIssue]
structure CompanyDischarge where
  period : ExclusionLaw.CompanyPeriod
  facts : Cancellation.Facts
  attributesAfterTax : Cancellation.Attributes
  sCorporation : Bool
  basisAttributeLimitsAndFarmCapacityConfirmed : Bool
  deriving Repr, ToJson, FromJson
def availableCOD (q : CompanyDischarge) :=
  let d := q.facts
  let a := q.attributesAfterTax
  q.basisAttributeLimitsAndFarmCapacityConfirmed && (ExclusionLaw.withinYear q.period) &&
   d.personalObligationOrSubjectProperty && d.year == 2025 && d.year == q.period.fromDate.year &&
   d.deductibleIfPaid ≤ d.cancellation && d.cancellation ≤ d.liabilitiesImmediatelyBefore && a.foreign == 0 &&
   (a.passiveLoss == 0 || a.passiveCredit == 0) && d.cCorporation != q.sCorporation &&
   !(d.purpose matches .student _ | .residence _)
def debtReductionOnCompany (x : CompanyDischarge) :=
  let v := Cancellation.determine true x.facts
  Cancellation.reduce true v.reducing x.attributesAfterTax
def canceledDebtStateRows (x : CompanyDischarge) : List Finding :=
  let y := ExclusionLaw.amendments x.period
  let ok := availableCOD x
  let d := x.facts
  let r := Cancellation.determine true d
  let l := debtReductionOnCompany x
  let business := match d.purpose with | .qualifiedBusinessNotFarm f => some f | _ => none
  let farm := match d.purpose with | .farming f => some f | _ => none
  let elect := business.any (·.federalElection)
  [amountIf ok r.taxable ++ amountIf ok r.reducing ++ reviewIf (!ok) "Check year, deductible costs and year-end attribute limits.",
   shareIf ok (Cancellation.creditUsed l) 1000 ++ instructionIf ok "Allocate Part 11 credit reductions proportionally.",
   amountIf ok 0 ++ instructionIf ok "No reduction to a foreign tax credit carryover.",
   ratioIf ok (Cancellation.unit true) (Cancellation.creditUnit true),
   amountIf (ok && farm.isSome) ((farm.map (Cancellation.farmRoom true)).getD 0),
   amountIf (ok && y.any Prod.fst && business.isSome) r.businessReal,
   instructionIf (ok && elect) "The federal election binds. Apply the §108(c) limits and the C corporation exclusion.",
   instructionIf (ok && business.isSome && !elect) "Separate California election barred.",
   instructionIf (y.any Prod.fst) "Apply the 1993 debt-discharge amendments.",
   instructionIf (y.any Prod.snd && x.sCorporation) "Apply §108(d)(7) to the S corporation at entity level.",
   instructionIf true "California disallows §108(i) reacquisition deferral."]
def companyInsolvent : CompanyDischarge :=
  let a : Cancellation.Attributes := {nol := [1000],business := [8000,2000]}
  ⟨⟨⟨2025,1,1⟩,⟨2025,12,31⟩,⟨2025,12,1⟩,none⟩,
    ⟨2025,true,false,false,30000,20000,15000,0,false,true,.ordinary⟩,a,false,true⟩
theorem taxable_debt_and_attribute_haircut :
    availableCOD companyInsolvent = true ∧
    (Cancellation.determine true companyInsolvent.facts).taxable = 5000 ∧
    Cancellation.creditUsed (debtReductionOnCompany companyInsolvent) = 999000 ∧
    CompanyGroupLaw.oldTreatment (CompanyGroupLaw.historicRecovery 7999) = some (0,false) :=
  by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
