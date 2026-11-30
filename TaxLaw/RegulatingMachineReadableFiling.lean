import TaxLaw.IncomeAndTransferCalendars
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open ReturnsData (Workload)
open California (Date)

def requiredReturnCount (partnership : Bool) (year : Nat) :=
  if year≥2022 then 10 else
  if partnership && year≥2018 then 200-50*(year-2018)
  else if year==2021 then 100 else 250

structure FederalPreparer where
  yearFiled : Nat
  taxYearBegan : Date
  boundBy6011aRules : Bool
  chapter21or24 : Bool
  currentDISC : Bool
  formerDISCorFSC : Bool
  allowances912 : Bool
  partnershipSize : Option Nat
  otherRequiredReturns : Nat
  plansReported6058 : Nat
  financialInstitution1471d5Liable1461or1474a : Bool
  incomeReturnOfIndividualEstateOrTrust : Bool
  currentFirm : Workload
  preparerAppliedAndSecretaryFoundOnlyDialUpSatelliteOrNoInternet : Bool
  coveredByRequiredMediaRegulations : Bool
  return6039K : Bool
  taxExemptEntityPartyToProhibited4965e1WithTaxableParty : Bool
  organizationAnnual511Return : Bool
  deriving Repr, ToJson, FromJson

def requisiteCount (q : FederalPreparer) :=
   requiredReturnCount q.partnershipSize.isSome q.yearFiled

def numericalPermission (q : FederalPreparer) :=
   q.otherRequiredReturns+q.plansReported6058 ≥ requisiteCount q ||
      q.financialInstitution1471d5Liable1461or1474a

def specifiedPreparer (q : FederalPreparer) : Bool :=
  q.currentFirm.federalIndividualEstateTrustReasonablyExpectedForFirm>10

def mandatoryPreparer (q : FederalPreparer) :=
   q.incomeReturnOfIndividualEstateOrTrust && ReturnsData.usElectronic q.currentFirm

def specialFund (q : FederalPreparer) :=
    q.return6039K && q.taxYearBegan.valid && q.taxYearBegan.stamp>20250704

def mustUseMedia (q : FederalPreparer) :=
   mandatoryPreparer q || q.partnershipSize.any (·>100) || specialFund q ||
   q.organizationAnnual511Return ||
   (!q.incomeReturnOfIndividualEstateOrTrust && numericalPermission q && q.coveredByRequiredMediaRegulations)

theorem ordinary_permission_alone (q : FederalPreparer)
   (h : ¬q.incomeReturnOfIndividualEstateOrTrust ∧ q.partnershipSize=none ∧ ¬specialFund q ∧
      ¬q.organizationAnnual511Return) :
    mustUseMedia q ↔ numericalPermission q ∧ q.coveredByRequiredMediaRegulations := by
   simp [mandatoryPreparer,mustUseMedia,h.1,h.2.1,h.2.2.1,h.2.2.2]

theorem preparer_at_eleven (q : FederalPreparer) :
   mandatoryPreparer q ↔ q.incomeReturnOfIndividualEstateOrTrust ∧
    q.currentFirm.federallyFiledByPreparer ∧ 11≤q.currentFirm.federalIndividualEstateTrustReasonablyExpectedForFirm ∧
     ¬q.currentFirm.usExclusionOrGrantedWaiver := by
   simp [mandatoryPreparer,ReturnsData.usElectronic,and_assoc]
   omega

inductive MediaEffect where
 | instruction (rule : String)
 | requiredBySpecifiedRules (electronic : Bool)
 | minimumReturns (count : Nat)
 | deadline (purpose : String) (due : Option Date)
 | declarationUnder (rule : String)
 | monetaryCents (result : Int)
 deriving Repr, DecidableEq, ToJson

def media (condition except : Bool) (law : String) :=
  clause condition except (.instruction law : MediaEffect)

def forms6011 (q : FederalPreparer) : Plan MediaEffect :=
  let disc := q.currentDISC || q.formerDISCorFSC
  let partner := q.partnershipSize.isSome
  let transition := partner && q.yearFiled≥2018 && q.yearFiled<2022
  let y := q.yearFiled
  let w := q.currentFirm
  let prepared := q.incomeReturnOfIndividualEstateOrTrust && w.federallyFiledByPreparer
  let threshold := fun (applies : Bool) (n : Nat) => [clause applies False (.minimumReturns n : MediaEffect)]
  ⟨"US:6011",[
   [media q.boundBy6011aRules false "Liable taxpayer or collector must supply prescribed return or statement with all required information."],
   [media q.chapter21or24 false "Secretary may require helpful or necessary identification."],
   [media disc false "Tax-year reporting for DISC, former DISC or former FSC."],
   [media disc false "Provide prescribed information to Secretary and all shareholders during year."],
   [media disc false "Retain required records."],
   [media q.currentDISC false "DISC must file returns as prescribed."],
   [media q.allowances912 false "May require type and amount of excludable allowances on individual's income return."],
   [media true false "Regulate standards for machine-readable returns.",
    media q.incomeReturnOfIndividualEstateOrTrust (mandatoryPreparer q) "Retain right to paper under the general rule.",
    clause True False (.requiredBySpecifiedRules (mustUseMedia q))],
   [media true false "Observe numerical and reasonable-cost constraints in regulation."],
   [media (numericalPermission q) false "Numerical condition permits a magnetic media requirement."],
   [media true false "Consider ability to comply at reasonable cost."],
   [media (prepared && specifiedPreparer q) w.usExclusionOrGrantedWaiver "Require preparer's electronic filing."],
   [media prepared false "Return filed by its preparer."],
   [media (prepared && specifiedPreparer q) false "Specified preparer in the filing year."],
   [media (specifiedPreparer q) false "More than ten such filings reasonably expected."],
   [media q.incomeReturnOfIndividualEstateOrTrust false "Individual, estate or trust subtitle A return."],
   [media q.preparerAppliedAndSecretaryFoundOnlyDialUpSatelliteOrNoInternet false "Secretary may waive on geographic inability."],
   [media q.financialInstitution1471d5Liable1461or1474a false "No numerical limit for this covered financial institution."],
   threshold true (requisiteCount q),threshold (y<2021 && !transition) 250,threshold (y==2021 && !partner) 100,
   threshold (y>2021) 10,threshold transition (requisiteCount q),
   threshold (partner && y==2018) 200,threshold (partner && y==2019) 150,
   threshold (partner && y==2020) 100,threshold (partner && y==2021) 50,
   [media (q.partnershipSize.any (·>100)) false "Partnership with more than one hundred partners must use magnetic media."],
   [media (q.plansReported6058>0) false "Count each plan under §6058 as a separate return."],
   [media (specialFund q) false "Qualified opportunity or rural opportunity fund must file §6039K return in machine-readable form."],
   [media true false "Secretary may encourage electronic filing including by mass communications."],
   [media true false "Secretary may arrange incentives for electronic filing."],
   [media q.taxExemptEntityPartyToProhibited4965e1WithTaxableParty false
       "Taxable party must disclose the prohibited transaction by statement to each exempt party under §4965(c)."],
   [media q.organizationAnnual511Return false "Organization annual return relating to §511 must be electronic."],
   [media true false "Subparts B and C can require income, estate and gift returns without liability."]]⟩

def workloadExample (federal state : Nat) : Workload :=
  ⟨federal,true,false,101,state,true,true,true,false⟩

def preparerScenario (filings : Nat) : FederalPreparer :=
  ⟨2026,⟨2025,1,1⟩,true,false,false,false,false,none,10,0,false,true,
    workloadExample filings 25,false,true,false,false,false⟩

theorem two_number_rules :
    numericalPermission (preparerScenario 10)=true ∧ mustUseMedia (preparerScenario 10)=false ∧
    mustUseMedia (preparerScenario 11)=true ∧
    specialFund {preparerScenario 10 with return6039K:=true,taxYearBegan:=⟨2025,7,4⟩}=false ∧
    specialFund {preparerScenario 10 with return6039K:=true,taxYearBegan:=⟨2025,7,5⟩}=true :=
   by decide +kernel
end TaxLaw.CodeConstructionLaw
