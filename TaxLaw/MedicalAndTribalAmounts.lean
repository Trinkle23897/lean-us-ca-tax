import TaxLaw.MedicareAccount
import TaxLaw.DirectAssignment
import TaxLaw.ExemptionComponents

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open ProtectedLaw

structure MedicalSavings138 where
  terms : AdvantageTerms
  payments : YearMSA
  deathRatherThanDisability : Bool -- true for death, false for disability in any post-event receipts
  deriving Repr, ToJson, FromJson

def medicalAdvantage138 (x : MedicalSavings138) : List EstimateLine :=
  let c := x.terms
  let y := x.payments
  let good := (terms138 c).isSome && y.qualified
  let holder := good && !y.spouse220f8A
  let a := assembledMSA y
  let dollars := baseLine holder
  let later := dollars (exemptPart y)
  let exempt := fun (f : UseOfPayment → Bool) => dollars
    ((y.receipts.filter (fun r => f r.useFor)).map (fun r => r.cash+r.distributedPropertyAtCurrentValue)).sum
  let transfer := exempt (fun k => match k with | .trustee v => v | _ => false)
  let assets := a.priorDec31Assets
  [baseLine good y.hhsEligible,metTest good,metTest c.designated,metTest c.restrictedToHHSAndOwnTrusteeTransfers,
   baseLine good y.hhsEligible,transfer,metTest c.instrumentAllowsSuchTransfersInAndOut,metTest c.plan1859b3,
   taxLine holder "Apply §220 as modified.",exempt (fun k => match k with | .care _ b => !b | _ => false),
   taxLine holder "Disregard §220(d)(2)(C).",fractionLine holder (HealthPay.extraTax a) 10,
   dollars (priorPart y),fractionLine holder (5*assets-3*y.deductibleJanuary1) 5,dollars assets,
   fractionLine holder (3*y.deductibleJanuary1) 5,taxLine holder "Replace §220(f)(4) additional tax.",later,
   baseLine (holder && !x.deathRatherThanDisability) (exemptPart y),baseLine (holder && x.deathRatherThanDisability) (exemptPart y),
   metTest holder,numbers holder y.priorDecemberBalances.length,dollars (priorPart y+exemptPart y),
   dollars (y.receipts.map (·.distributedPropertyAtCurrentValue)).sum,
   exempt (fun k => match k with | .errorToHHSPremiumAndItsNetIncome => true | _ => false),transfer,
   taxLine (good && y.spouse220f8A) "Inherited account under §220(f).",
   metTest good,baseLine good c.closeYearFMV,taxLine good "Furnish to holder.",
   quarterDate good ⟨c.reportYear+1,1,31⟩,taxLine good "Prescribed reporting manner.",
   taxLine good "Exclude from §220(i) and numerical count under (j)."]

def tribalMedical (x : Redress.Benefit) : List EstimateLine :=
  let a := onlyMedical x
  let typeCheck := fun k => baseLine (x.code==k && a.isSome) (a.getD 0)
  let refer := fun k => taxLine true ((consult true k).getD "")
  [knownDollars a,metTest a.isSome,typeCheck .IHSprogram,typeCheck .tribalCareOrReimbursement,
   typeCheck .tribalPlan,typeCheck .supplementFederal,metTest x.providerAndCareQualified,
   refer .tribe,refer .organization,refer .medicalCare,refer .accidentHealthPlanOrInsurance,
   taxLine x.memberSpouseOrDependent "Modified §152.",baseLine a.isSome x.alreadyExcludedOrDeductible]

def tribalWelfare (p : Sponsor × Redress.Welfare) : List EstimateLine :=
  let x := p.2
  let a := generalWelfare p
  let culture := x.culturalItemReimbursementOrHonorariumForTransmittingCulture
  let sponsor := metTest (p.1 != .other)
  [knownDollars a,metTest a.isSome,metTest x.guidelinesFavorNoGoverningMember,
   metTest (x.generallyAvailableUnderGuidelines && x.promotesWelfareNotLavish && (!x.compensation || culture)),
   metTest x.generallyAvailableUnderGuidelines,metTest x.promotesWelfareNotLavish,metTest x.promotesWelfareNotLavish,
   metTest (!x.compensation || culture),sponsor,sponsor,metTest x.memberSpouseOrDependent,
   taxLine true ((consult false .lavishGuidelines).getD ""),metTest x.tribalGovernmentProgramIncludingEstablishedCustom,
   taxLine culture "Disregard as compensation."]

def settlementTrust139G (q : Redress.Alaska × Writing) : List EstimateLine :=
  let w := q.2
  let a := {q.1 with writtenAndSpecifiedAmountScopeDurationAndRevocability:=sufficient w}
  let ok := Redress.assignment a
  [baseLine ok a.assigned,metTest w.assignedInWritingToSettlementTrust,
   metTest (w.beforeNativeCorporationReceived && !a.corporationReceivedBeforeAssignment),
   baseLine ok a.receivedThisYearByTrust ++ taxLine ok a.character,
   metTest (w.specifiedOneOrMorePaymentsAmountAndScopeWithReasonableParticularity && w.fixedDollarsOrPercentage),
   metTest (sufficient w),metTest w.statedPerpetuityOrTerm,metTest w.revocable?.isSome,
   baseLine ok 0,metTest a.between646hParties]

def externalAuthority140 (f : Redress.FederalExemption) : List EstimateLine :=
  let cited := Redress.authority f
  let read := fun k => taxLine (cited==Redress.authority k) cited
  [taxLine true cited,read .overseasLoss,read .veterans,read .shipContractor,read .reserveBank,
   read .medalPension,read .publicHealthOfficers]

def tribalPayment : Redress.Alaska × Writing :=
  (⟨true,true,true,false,20000,8000,"dividend"⟩,⟨true,true,true,true,true,some false⟩)

theorem medicare_owner_only :
    HealthPay.extraTax (assembledMSA (memberOfPlan false))=2500 ∧
    HealthPay.extraTax (assembledMSA (memberOfPlan true))=0 := by decide

end TaxLaw.IncomeDeductionsLaw
