import TaxLaw.MarketEntries
import TaxLaw.ForeignEnergyExposure
import TaxLaw.PersonalDayCounts
import TaxLaw.SeparateMortgagePool
import TaxLaw.ServiceOrLease
import TaxLaw.TribalState

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

open California (Date)
inductive SubjectForm where
  | individual | partnership | corporate | estate | trust | association | jointStock | insurer
  deriving Repr, DecidableEq, ToJson, FromJson

inductive RoleTerm where
  | fiduciary | stock | shareholder | state | dc | treasury | treasuryDelegate | agencyDelegate | justiceDelegate | commissioner | taxpayer | armedServices | withholdingAgent | spouse2516 | organization | publicOfficial | levy | attorneyGeneral | taxCourt | legacyCode | enrolledActuary | ira | annuity | jointReturn | outsideDistrict | tin | puertoRico | thrift | multipleParty | designatedMarket
  deriving Repr, DecidableEq, ToJson, FromJson

inductive PreparationWork where
  | paidPreparer | employerOfPaidPreparer | solelyMechanical | ownEmployer | asFiduciary | noticeRefund | none
  deriving Repr, DecidableEq, ToJson, FromJson

inductive UtilityClass where
  | lightHeatWater | regulatedTransit | transportMotor | railOrOil | pipelineGas | telephone | airline | waterCarrier | railLease | railParent | none
  deriving Repr, DecidableEq, ToJson, FromJson

structure CodeSubject where
  form : SubjectForm := .individual
  roles : List RoleTerm := []
  domesticRule : Bool := false
  usCitizen : Bool := false
  dateStudied : Date := ⟨2025,12,31⟩
  relinquishes877A : Option Date := none
  estateExcludesForeignIncome : Bool := false
  usCourtSupervises : Bool := false
  usControlsSubstantial : Bool := false
  preparer : PreparationWork := .none
  regulatedSource : UtilityClass := .none
  annualIncome : Nat := 0
  regulatedIncome : Nat := 0
  approvedAdditional : Nat := 0
  mutualWithoutStock : Bool := false
  body501c3 : Bool := false
  bloodCollector : Bool := false
  registeredExcise : Bool := false
  fdaRegistered : Bool := false
  specialOffHighwayLoad : Bool := false
  impairedOnHighwayByDesign : Bool := false
  stationaryShelterTrailer : Bool := false
  dateClosing : Option Date := none
  fiscalConfirmed : Bool := false
  cashMethod : Bool := false
  tribalAuthority : Option Tribal.Government := none
  deriving Repr,ToJson,FromJson

structure EvaluatedTransaction where
  relevant : Bool
  profitOrBusiness : Bool
  meaningfulApartFromTax : Bool
  substantialNonTaxPurpose : Bool
  pretaxExpectedGross : Int
  expensesIncludingFees : Nat
  netBenefits : Nat
  netProfitSubstantial : Bool
  dependsOnProfit : Bool
  solelyTaxBasedAccounting : Bool
  deriving Repr,ToJson,FromJson

def profitEvidence (t : EvaluatedTransaction) :=
  t.pretaxExpectedGross > (t.expensesIncludingFees : Int) && t.netProfitSubstantial
def hasSubstance (person : Bool) (t : EvaluatedTransaction) : Option Bool :=
  if t.relevant && (!person || t.profitOrBusiness) then
    some (t.meaningfulApartFromTax && t.substantialNonTaxPurpose && !t.solelyTaxBasedAccounting &&
      (!t.dependsOnProfit || profitEvidence t)) else none

structure TitleTopics where
  subject : CodeSubject := {}
  energy : Option SupplyChain := none
  presence : Option Presence2025 := none
  substance : Option EvaluatedTransaction := none
  mortgages : Option DefinitionLaw.PoolFacts := none
  housing : Option DefinitionLaw.RealSecurity := none
  staff : Option (DefinitionLaw.EmploymentUse × DefinitionLaw.OnPayroll) := none
  unionCase : Option DefinitionLaw.Bargain := none
  basis : Option DefinitionLaw.Basis := none
  disposition : Option DefinitionLaw.Disposed := none
  value : Option DefinitionLaw.PropertyValue := none
  rented : Option DefinitionLaw.Agreement := none
  services : Option DefinitionLaw.Arrangement := none
  unpaid : Option DefinitionLaw.CharityPayment := none
  church : Option DefinitionLaw.Association := none
  deriving Repr,ToJson,FromJson

def incorporated (k : SubjectForm) :=
  [SubjectForm.corporate,.association,.jointStock,.insurer].contains k
def citizenOnDay (q : CodeSubject) := q.usCitizen &&
  q.relinquishes877A.all (fun d => q.dateStudied.stamp < d.stamp)
def federalPerson (q : CodeSubject) (res : Option AlienYears) : Option Bool :=
  match q.form with
  | .individual =>
    if citizenOnDay q then some true else
    if !q.dateStudied.valid || q.dateStudied.year != 2025 then none else
    res.map (fun r => r.first.any (fun d => d.stamp ≤ q.dateStudied.stamp) &&
      r.last.any (fun d => q.dateStudied.stamp ≤ d.stamp))
  | .estate => some (!q.estateExcludesForeignIncome)
  | .trust => some (q.usCourtSupervises && q.usControlsSubstantial)
  | _ => some q.domesticRule
def utilityEntity (s : CodeSubject) :=
  let n := s.regulatedIncome+s.approvedAdditional
  incorporated s.form && s.regulatedSource != .none && s.annualIncome > 0 &&
    n ≤ s.annualIncome && 5*n ≥ 4*s.annualIncome
def cooperative19 (s : CodeSubject) (q : DefinitionLaw.Association19) :=
  if s.mutualWithoutStock then DefinitionLaw.qualifies19 {q with kind := .domesticBuilding}
  else some false

structure CodeAnswers where
  usPerson : Option Bool
  utility : Bool
  returnPreparer : Bool
  bloodAgency : Bool
  nonHighway : Bool
  residentYear : Option AlienYears
  sourceAccount : Option PFEResult
  substance : Option Bool
  association19 : Option Bool
  cooperativeBank : Option Bool
  mortgage : Option DefinitionLaw.Mortgage
  entireLoan : Option Bool
  substituteBasis : Bool
  nonrecognition : Bool
  value : Option Nat
  rental : Option DefinitionLaw.VehicleTerms
  service : Option DefinitionLaw.Treatment
  agencyEmployee : Bool
  bargain : Option Bool
  unreceived : Option (Nat × Nat)
  churchPreserved : Bool
  deriving Repr,DecidableEq,ToJson

def titleAnswers (x : TitleTopics) : CodeAnswers :=
  let q := x.subject
  let r := if q.form == .individual then x.presence.bind testAlien else none
  let lender := x.mortgages.map (·.wholeAssociation)
  ⟨federalPerson q r,utilityEntity q,
    q.preparer == .paidPreparer || q.preparer == .employerOfPaidPreparer,
    q.body501c3 && q.bloodCollector && q.registeredExcise && q.fdaRegistered,
    (q.specialOffHighwayLoad && q.impairedOnHighwayByDesign) || q.stationaryShelterTrailer,
    r,x.energy.bind screenSupplier,x.substance.bind (hasSubstance (q.form == .individual)),
    lender.bind DefinitionLaw.qualifies19,lender.bind (cooperative19 q),x.mortgages.bind DefinitionLaw.corporatePool,
    x.housing.bind DefinitionLaw.deemEntire,x.basis.any (DefinitionLaw.incidence .subtitleA .substituted),
    x.disposition.any (DefinitionLaw.transaction .subtitleA),x.value.bind DefinitionLaw.forRecognition,
    x.rented.bind DefinitionLaw.renting,x.services.bind DefinitionLaw.leased,
    x.staff.any DefinitionLaw.includesAgent,x.unionCase.bind DefinitionLaw.permittedAgreement,
    x.unpaid.bind DefinitionLaw.unreceived,(x.church.bind (DefinitionLaw.preserved .title26)).isSome⟩

def analyzeDefinitions (x : TitleTopics) := some (titleAnswers x)
def financialDefinitions : TitleTopics :=
  {subject := {form := .association,domesticRule := true},
    mortgages := some (DefinitionLaw.securitiesEx 95000),services := some (DefinitionLaw.works false),
    value := some ⟨true,125000,147000⟩}

theorem equal_cost_ratio_permitted :
    (pfeExposure (supplyPlant 60)).material = some false ∧
    (pfeExposure (supplyPlant 61)).material = some true := by decide +kernel
theorem fifteen_debt_boundary :
    excessiveForeignDebt {debtBps := 1500} ∧
    !excessiveForeignDebt {debtBps := 1500,market := .nationalExchange} := by decide +kernel
theorem short_visit_weight :
    Conform.satisfies (Conform.visit 138 false false).days ∧
    !Conform.satisfies (Conform.visit 137 false false).days := by decide +kernel
def namedDefinitionRows (x : TitleTopics) : TradeRows :=
  let v := titleAnswers x
  let q := x.subject
  let ok (b : Bool) := traceIf b "Applicable"
  let role (s : RoleTerm) := ok (q.roles.contains s)
  let utility (s : UtilityClass) := ok (q.regulatedSource == s && v.utility)
  let company := incorporated q.form
  let firm := q.form == .partnership || company
  let us := v.usPerson == some true
  let lender := x.mortgages.map (·.wholeAssociation)
  let assets := lender.bind DefinitionLaw.period19
  let asset (s : DefinitionLaw.LoanAsset) := ok (assets.any (fun a => a.otherHoldings.any (fun p => p.1 == s)))
  let preparation (s : PreparationWork) := ok (q.preparer == s)
  let typed (s : SubjectForm) := ok (q.form == s && us)
  let extent (s : DefinitionLaw.Origin) := ok (x.basis.any (DefinitionLaw.incidence .subtitleA s))
  let day (t : Option Date) := dateIf t.isSome (t.getD q.dateStudied)

  List.flatten
    [[[traceIf true "Apply absent contrary language or incompatible context"],
      [traceIf true "Apply absent contrary language or incompatible context"],
      [ok (q.form == .partnership)],
      [ok company],
      [ok (firm && us)],
      [ok (firm && !us)],
      [role .fiduciary],
      [role .stock],
      [role .shareholder],
      [ok (q.roles.contains .dc || q.roles.contains .state)],
      [ok (q.roles.contains .dc || q.roles.contains .state)],
      [role .treasury],
      [ok (q.roles.contains .treasury || q.roles.contains .treasuryDelegate)],
      [ok (q.roles.contains .agencyDelegate || q.roles.contains .treasuryDelegate || q.roles.contains .justiceDelegate)],
      [role .treasuryDelegate],
      [role .agencyDelegate],
      [role .justiceDelegate],
      [role .commissioner],
      [role .taxpayer],
      [role .armedServices],
      [role .withholdingAgent],
      [role .spouse2516],
      [role .organization],
      [ok (v.association19 == some true)],
      [ok (lender.any (·.supervisedAndExaminedByLaw))],
      [ok (lender.any (·.acquiresPublicSavingsAndInvestsInLoansPrincipally))],
      [ok (v.association19 == some true || v.cooperativeBank == some true)],
      [asset .cash],
      [asset (.publicObligationOrInstrumentalitySecurity false)],
      [asset .authorizedStateMemberDepositInsurerCertificateOrObligation],
      [asset .securedByMemberDepositOrShare]],
     List.replicate 3 [asset .qualifiedLoansVthroughVII, ok (v.entireLoan == some true)],
     [[asset .propertyFromDefaultAndLiquidationOfVthroughVII],
      [asset .qualifyingEducationOrVocationalRegulatedLoan],
      [asset .associationPropertyUsedInSavingsLoanBusiness],
      [ok (assets.any (fun a => !a.remicHoldings.isEmpty))],
      [ok (lender.any (·.electRegulatoryAverage))],
      [ok v.agencyEmployee],
      [role .levy],
      [role .attorneyGeneral],
      [day q.dateClosing],
      [ok q.fiscalConfirmed],
      [traceIf q.cashMethod "Paid", traceIf (!q.cashMethod) "Use established accounting method"],
      [role .publicOfficial],
      [role .taxCourt],
      [role .legacyCode],
      [role .legacyCode],
      [ok us],
      [typed .individual],
      [typed .partnership],
      [ok (company && us)],
      [typed .estate],
      [typed .trust],
      [ok (q.form == .trust && q.usCourtSupervises)],
      [ok (q.form == .trust && q.usControlsSubstantial)],
      [ok (q.form == .estate && !us)],
      [ok (q.form == .trust && !us)],
      [ok q.mutualWithoutStock],
      [ok (lender.any (·.supervisedAndExaminedByLaw))],
      [ok (v.cooperativeBank == some true)],
      [ok (v.cooperativeBank == some true)],
      [ok v.utility],
      [ok (v.utility && [UtilityClass.lightHeatWater,.regulatedTransit,.transportMotor].contains q.regulatedSource)],
      [utility .lightHeatWater],
      [utility .regulatedTransit],
      [utility .transportMotor],
      [ok (v.utility && [UtilityClass.lightHeatWater,.regulatedTransit,.transportMotor].contains q.regulatedSource)],
      [utility .pipelineGas],
      [utility .railOrOil],
      [utility .telephone],
      [utility .airline],
      [utility .waterCarrier],
      [utility .railLease],
      [utility .railParent],
      [ok v.utility],
      [traceIf true "Repealed"],
      [role .enrolledActuary],
      [ok v.returnPreparer],
      [ok (!v.returnPreparer && q.preparer != .none)],
      [preparation .solelyMechanical],
      [preparation .ownEmployer],
      [preparation .asFiduciary],
      [preparation .noticeRefund],
      [ok (q.roles.contains .ira || q.roles.contains .annuity)],
      [role .ira],
      [role .annuity],
      [role .jointReturn]],
     List.replicate 3 [traceIf (us && q.form == .individual && q.roles.contains .outsideDistrict) "DC district for jurisdiction and summons"],
     [[ok (q.tribalAuthority.bind Tribal.resolved == some true)],
      [checkIf q.tribalAuthority.isSome "Preserve special treatment for Alaska"],
      [role .tin],
      [ok v.substituteBasis],
      [extent .transferred],
      [extent .exchanged],
      [extent .transferred],
      [extent .exchanged],
      [ok v.nonrecognition],
      [ok (v.bargain == some true)],
      [traceIf true "Repealed"],
      [ok (v.nonHighway && q.specialOffHighwayLoad)],
      [ok q.specialOffHighwayLoad],
      [ok q.impairedOnHighwayByDesign],
      [ok q.stationaryShelterTrailer],
      [ok v.bloodAgency],
      [ok q.body501c3],
      [ok q.bloodCollector],
      [ok q.registeredExcise],
      [ok q.fdaRegistered],
      [day q.relinquishes877A],
      [checkIf q.usCitizen "Verify possible childhood exception"]]]
def serviceDefinitionRows (x : TitleTopics) : TradeRows :=
  let v := titleAnswers x
  let ok (b : Bool) := traceIf b "Applicable"
  let role (s : RoleTerm) := ok (x.subject.roles.contains s)
  let s := x.services
  let w := s.bind (·.ordinary)
  let service := v.service == some .mandatoryService
  let onPlant (i : Nat) := ok (s.any (fun p => DefinitionLaw.specialPlant p.plant &&
    match p.plant with
    | .operatingWaste .. => i == 0
    | .electricityOrHeatToRecipient .. => i == 1
    | .operatingWaterTreatmentUnder212 => i == 2
    | .operatingStorage48c6 .. => i == 3
    | .other => false))
  let has (i : DefinitionLaw.Incident) := ok (s.any (fun p => p.incidentsOfRecipientOrRelated.contains i))
  let pay (t : Option Nat) := valueIf t.isSome ((t.getD 0 : Nat) : Int)
  let rents := x.rented
  let r := x.mortgages
  let m := v.mortgage.isSome && v.mortgage != some .outside
  let t := x.substance
  let app := v.substance.isSome

  List.flatten
    [[[traceIf true "Inclusive definition"],
      [role .puertoRico],
      [ok s.isSome],
      [ok (v.service == some (.ordinaryReviewOfContract true))],
      [ok (w.any (·.recipientHasPhysicalPossession))],
      [ok (w.any (·.recipientControls))],
      [ok (w.any (·.recipientSignificantEconomicOrPossessoryInterest))],
      [ok (w.any (·.providerNoSeriousFinancialRiskFromNonperformance))],
      [ok (w.any (·.providerNoSignificantConcurrentServiceToUnrelatedPersons))],
      [ok (w.any (·.priceDoesNotSubstantiallyExceedPeriodRent))],
      [ok (v.service == some (.ordinaryReviewOfOtherArrangement true))],
      [ok service],
      [ok service],
      [onPlant 0],
      [onPlant 1],
      [onPlant 2],
      [onPlant 3],
      [ok (s.any (·.claimsToProvideService))],
      [ok service],
      [onPlant 0],
      [onPlant 1],
      [onPlant 1],
      [onPlant 2],
      [onPlant 3],
      [ok (s.any (fun p => p.incidentsOfRecipientOrRelated.any DefinitionLaw.adverse))],
      [has .operates],
      [has (.nonperformance true true false false)],
      [has (.cheaperPerformance true false)],
      [has (.optionOrObligationBuyAnyPortion true false)],
      [ok (s.any (fun p => p.incidentsOfRecipientOrRelated.any DefinitionLaw.adverse))],
      [ok (s.any (fun p => p.incidentsOfRecipientOrRelated.any (fun i => !DefinitionLaw.adverse i)))],
      [has .aloneInspectionSovereigntyOrBreach],
      [has .burdensOrBenefitsSolelyLawChange],
      [ok (s.any (fun p => p.incidentsOfRecipientOrRelated.any (fun i => !DefinitionLaw.adverse i)))],
      [ok (s.any (fun p => p.incidentsOfRecipientOrRelated.any (fun i => !DefinitionLaw.adverse i)))]],
     List.replicate 3 [ok (v.service == some .subsectionInapplicable)],
     [[checkIf s.isSome "Service and leasing regulations"]],
     List.replicate 4 [role .multipleParty],
     [[pay v.value],
      [ok (v.rental.any (·.mustTreatAsLease))],
      [ok (v.rental.any (·.mustTreatAsLease))]],
     List.replicate 3 [ok (v.rental.any (·.lesseeCannotOwnDuringTerm))],
     [[ok (rents.any (fun g => g.personalLiability + DefinitionLaw.pledged g.pledgesSoSecured ≥ g.acquisitionDebt))],
      [pay (rents.map (·.personalLiability))],
      [pay (rents.map (fun g => DefinitionLaw.pledged g.pledgesSoSecured))],
      [pay (rents.map (·.acquisitionDebt))],
      [ok (rents.any (·.separateWrittenSignedCertificationUnderPerjury))],
      [ok (rents.any (fun g => 2*g.intendedBusinessUse > g.totalUse))],
      [ok (rents.any (·.statementLegiblyReportsFederalOwnerNotice))],
      [ok (rents.any (fun g => !g.lessorKnowsFalse))],
      [ok (rents.any (fun g => DefinitionLaw.clause g.adjustment))],
      [ok (rents.any (fun g => g.adjustment == .dealer true true))]],
     List.replicate 3 [ok m],
     [[ok (r.any (fun p => p.substantiallyAllDebt && 2*p.mortgagesIncludingInterests > p.allDebtsIncludingInterests))],
      [ok (r.any (fun p => p.classesByEstablishedMaturities.eraseDups.length ≥ 2))],
      [ok (r.any (·.paymentsRelatedIncludingUnderlyingTerms))],
      [ok (m && r.any (·.portionOnly))],
      [ok (v.association19 == some true)],
      [ok (r.any (fun p => p.classesByEstablishedMaturities.eraseDups.length ≥ 2))]],
     List.replicate 4 [ok (m && r.any (·.reitOrQualifiedSub))],
     [[role .thrift]],
     List.replicate 4 [traceIf (x.subject.roles.contains .thrift) "Qualified fund subject to limits, statutory nondiscrimination exception"],
     [[traceIf (x.subject.roles.contains .thrift) "Contributed basic pay remains wages"],
      [role .thrift],
      [role .thrift],
      [pay (v.unreceived.map Prod.fst)],
      [pay (v.unreceived.map Prod.fst)],
      [pay (v.unreceived.map Prod.snd)],
      [ok (x.unpaid.any (fun p => p.office == .legislativeSenatorRepresentativeDelegateOrResidentCommissioner))],
      [role .multipleParty],
      [role .designatedMarket],
      [ok v.churchPreserved],
      [ok (v.substance == some true)],
      [ok (app && t.any (·.meaningfulApartFromTax))],
      [ok (app && t.any (·.substantialNonTaxPurpose))],
      [ok (app && t.any profitEvidence), pay (t.map (·.netBenefits))],
      [pay (t.map (·.expensesIncludingFees))],
      [traceIf app "Treat related state and local effects as federal"],
      [ok (app && t.any (·.solelyTaxBasedAccounting))],
      [ok app],
      [ok app],
      [ok (x.subject.form == .individual && t.any (·.profitOrBusiness))],
      [ok app],
      [ok app]],
     List.replicate 6 [traceIf true "1 USC 1"],
     [[traceIf true "1 USC 2"],
      [traceIf true "1 USC 3"],
      [traceIf true "1 USC 4"],
      [traceIf true "1 USC 5"],
      [traceIf true "26 USC 7806(a)"]]]

def defineTermsRows (x : TitleTopics) : TradeRows :=
  namedDefinitionRows x ++ prohibitedSourceRows x.energy ++
    residenceDefinitionRows (if x.subject.form == .individual then x.presence else none) ++ serviceDefinitionRows x

def taxTermsLawCalcRule (k : String) (x : TitleTopics) : Option (Resolution CodeAnswers) := do
  guard (["US:7701"].contains k)
  let r ← analyzeDefinitions x
  return .onlyWhen true r r

theorem taxTermsLawCalc_exact (k : String) (x : TitleTopics) (r : CodeAnswers) :
    resolve (taxTermsLawCalcRule k) x = some r ↔ permits (taxTermsLawCalcRule k) x r :=
  prescribed_effect _ _ _

inductive DefinitionsInquiry where
  | defineTerms (facts : TitleTopics)
  deriving Repr, ToJson, FromJson

def taxTermsLawPlan : DefinitionsInquiry → Plan TradeEffect
  | .defineTerms x => ⟨"US:7701",defineTermsRows x⟩

abbrev taxTermsLawRule := readPlan taxTermsLawPlan
theorem taxTermsLaw_cases (k : String) (x : DefinitionsInquiry) (v : Judgments TradeEffect) :
    resolve (taxTermsLawRule k) x = some v ↔ permits (taxTermsLawRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
