import TaxLaw.WildfireReporting
import TaxLaw.ThreeStateEvents
import TaxLaw.FederalRateYears

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

def lossOfUseLines (x : ProtectedLaw.LossOfUse) : List EstimateLine :=
  let n := ProtectedLaw.periodCost x
  let value := baseLine n.isSome
  [value (n.getD 0),value (x.actualForPeriod-x.normalForPeriod),value x.actualForPeriod,value x.normalForPeriod]

-- Separate the two independent ways to satisfy the first event test.
structure AssistanceEvent where
  terms : Disaster.Assistance
  federal165 : Bool
  specified692 : Bool
  deriving Repr, ToJson, FromJson

def assistanceTerms (f : AssistanceEvent) :=
  {f.terms with terrorMilitary692orFederal165 := f.federal165 || f.specified692}

def disasterAidRows (f : AssistanceEvent) : List EstimateLine :=
  let x := assistanceTerms f
  let category := x.category
  let v := Disaster.relief x
  let n := Disaster.generalPayment x
  let payment := fun k => baseLine (category == k) n
  let exempt := fun (a : Bool) => [clause a x.identifiedUnder139e (Effect.dollars v.excluded)]
  let disaster := fun (a : Bool) => taxLine a "Qualified disaster"
  let mitig := category == .mitigationStaffordOrNationalFloodAtEnactment && x.propertyOwnerHazardMitigationNotDisposition
  [exempt (n>0),baseLine true n,payment .personalFamilyLivingFuneral,payment .residenceOrContents,
   payment .carrierDeathOrPersonalPhysicalInjury,payment .governmentalGeneralWelfare,
   baseLine (n>0) (x.amount-x.expenseAlreadyCovered),
   disaster (Disaster.isDisaster x),disaster f.specified692,disaster f.federal165,
   disaster x.catastrophicCarrierOrOtherPerSecretary,
   disaster (category == .governmentalGeneralWelfare && x.applicableAuthorityWarrantsAssistance),
   baseLine true v.barredWageCompensationSelfEmploymentBase,
   taxLine x.identifiedUnder139e "Disapply (a), (f) and (g)",exempt (category == .air406),
   exempt mitig, taxLine mitig "Covered hazard mitigation payment to owner",
   baseLine mitig v.prohibitedBasisIncrease,baseLine true v.prohibitedExpenditureDeductionOrCredit]

def relief139M (p : Disaster.FirePayment) : List EstimateLine :=
  let check := ExclusionLaw.from139M p
  let on := check.isSome
  let n := Disaster.federalFire p
  let defined := p.declaration165iForestOrRangeFire.any fun d =>
    d.valid && d.stamp>20141231 && d.stamp<20270101
  let apply := on && defined && p.compensatesResultingHarm && p.paidToOrForIndividual
  [baseLine on n ++ missingEstimate (p.taxYear≥2026 && !on) "Check declaration date and disjoint offsets",
   taxLine on "Apply wildfire definitions",
   baseLine apply (p.gross-p.lostWagesPaidByEmployerPortion-p.otherwiseCompensatedPortion),
   taxLine (on && defined) "Forest or range fire with qualifying declaration",
   taxLine apply "Coordinate excluded payments",baseLine apply n ++ taxLine apply "Bar duplicate deduction or credit",
   baseLine apply n ++ taxLine apply "Bar increase to basis"]

def recoveryPaid (year : Nat) (declaration : California.Date) : Disaster.FirePayment :=
  ⟨year,true,some declaration,true,25000,5000,6000⟩

theorem last_fire_declaration :
    (ExclusionLaw.from139M (recoveryPaid 2028 ⟨2026,12,31⟩)).map (·.reliefAndAntiDuplication) = some 14000 ∧
    (ExclusionLaw.from139M (recoveryPaid 2028 ⟨2027,1,1⟩)).map (·.reliefAndAntiDuplication) = some 0 ∧
    (ExclusionLaw.from139M (recoveryPaid 2025 ⟨2025,6,5⟩)).isNone := by decide +kernel

structure SettlementOffice where
  requestedPayerRecords : Bool
  payees : Option Nat
  aggregate : Option Nat
  report : ExclusionLaw.PublicMeasure
  deriving Repr, ToJson, FromJson

def reportLine (office : ExclusionLaw.FireOffice) (x : SettlementOffice) : EstimateLine :=
  let report := ExclusionLaw.published [office] x.report
  taxLine (report == some true) "Delivery, date and required contents satisfied" ++
   taxLine (report == some false) "Report requirements unmet" ++
   missingEstimate (x.report.officeAndProgram == office && report.isNone) "Check report date"

def localFireRows (zogg : Bool) (q : Disaster.Claim × SettlementOffice) : List EstimateLine :=
  let x := q.1
  let r := q.2
  let incident := if zogg then Disaster.Incident.zogg2020 else .kincade2019
  let office := if zogg then ExclusionLaw.FireOffice.analystZogg else .analystKincade
  let ok := Disaster.pgeClaim false incident x
  let covered := r.report.officeAndProgram == office
  let payer := x.source == .pgeOrSubsidiary && x.incident == incident
  let paid := fun (apply : Bool) => baseLine (ok && apply) x.amount
  [paid true,taxLine ok "Individual settlement exclusion",paid true,taxLine ok "Qualified taxpayer",
   paid x.ownershipOfRealProperty,paid x.residence,paid x.placeOfBusiness,
   taxLine payer "Settlement by PG&E or subsidiary",
   taxLine (payer && r.requestedPayerRecords) "Supply documents in requested form and manner to FTB",
   taxLine true "Tax relief for victims and section 41 evaluation",
   quarterDate true ⟨2028,12,1⟩ ++ reportLine office r,
   numbers (covered && r.payees.isSome) (r.payees.getD 0),
   baseLine (covered && r.aggregate.isSome) (r.aggregate.getD 0),
   taxLine true "Report in compliance with Government Code section 9795",
   quarterDate true ⟨2028,12,1⟩]

def reportSample (o : ExclusionLaw.FireOffice) : SettlementOffice :=
  ⟨true,some 200,some 2200000,ExclusionLaw.reportDate o 1⟩

def localSettlement (zogg : Bool) :=
  let p := (Recovery.pge true).statePayment
  if zogg then ({p with incident := .zogg2020,applicableCounty := "Tehama"},reportSample .analystZogg)
  else (p,reportSample .analystKincade)

theorem overlapping_settlements_once :
    Disaster.routes false (localSettlement true).1 = [.zogg,.general] ∧
    Disaster.excludedCA false (localSettlement true).1 = 30000 ∧
    Disaster.pgeClaim false .zogg2020 {(localSettlement true).1 with applicableCounty := "Sonoma"} = false :=
  by decide +kernel

structure FireStructure where
  payment : ExclusionLaw.Hardening
  report : SettlementOffice
  sharing : ExclusionLaw.SharedFireData
  deriving Repr, ToJson, FromJson

def protectedFireLines (f : FireStructure) : List EstimateLine :=
  let p := f.payment
  let r := f.report
  let shared := ExclusionLaw.shareWithAuthority f.sharing
  let a := p.authority == .mitigation8654_2
  let b := p.authority == .publicResources91510
  let on := p.taxYear≥2024 && p.taxYear<2031
  let good := p.activity != .unrelated && (p.activity != .wildfireLossMitigation || p.reducesRiskToResidentialStructureOrContents)
  let value := baseLine (on && good && (a || b)) p.eligibleActivityFinancialAssistanceReceived
  let program := fun (yes : Bool) => taxLine yes "Listed mitigation funding"
  [baseLine on (ExclusionLaw.hardenStructure p),taxLine on "Apply qualified payment and risk definitions",
   value,program a,program b,taxLine p.ownsTarget "Owner of targeted structure",
   taxLine p.reducesRiskToResidentialStructureOrContents "Wildfire risk mitigation",
   taxLine true "Section 41 evaluation of both individual and corporate relief",
   taxLine true "Relief for qualifying property owners",program a,program b,
   numbers r.payees.isSome (r.payees.getD 0) ++ baseLine r.aggregate.isSome (r.aggregate.getD 0),
   quarterDate true ⟨2029,12,1⟩ ++ reportLine .jointPowers r,
   taxLine shared.1 "FTB may share information" ++ taxLine shared.2 "Section 19542 binds recipient",
   quarterDate true ⟨2031,12,1⟩ ++ reportLine .emergencyServices r,quarterDate true ⟨2031,12,1⟩]

def defendHome : FireStructure :=
  ⟨⟨.structureHardening,2025,.mitigation8654_2,true,true,18000⟩,reportSample .jointPowers,⟨true,true,true⟩⟩
end TaxLaw.IncomeDeductionsLaw
