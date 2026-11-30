import TaxLaw.MarketEntries
import TaxLaw.NoticesBeforeInterest
import TaxLaw.BorrowedPortfolio
import TaxLaw.ElectionContinuityForS
import TaxLaw.TribalPurposeAndCatch

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
structure MunicipalHolder where
  eligibleClass : Bool
  passes146 : Bool
  passes147 : Bool
  carryAndCurrent : Nat × Nat × Nat × Nat
  preference57 : Nat
  taxableInterest : Nat × Nat
  denied265 : Nat × Nat
  investorTaxes : Int × Int
  deriving Repr, ToJson, DecidableEq

def financeInterest (u : BondLaw.PrivateCase) : Option MunicipalHolder := do
  let t ← (BondLaw.privateIncome u).toOption
  return ⟨t.qualifiesInClass,t.passesCap,t.general147,t.usesFromThirdSecondFirstAndCurrent,
    t.federalPreference,(t.us.taxable,t.state.taxable),(t.us.denied,t.state.denied),portfolioTaxes t.owner⟩

structure ProgramSources where
  principal : Option (BondLaw.Principal) := none
  lots : Option (BondLaw.Lots) := none
  prior : Option (BondLaw.Place × BondLaw.Continuing) := none
  outlay : Option (BondLaw.Snapshot × BondLaw.Outlay) := none
  ledger : Option (BondLaw.Window) := none
  plant : Option (BondLaw.Factory) := none
  former : Option (BondLaw.OldSmall) := none
  choice : Option (BondLaw.Producer) := none
  factory : Option (BondLaw.Producer) := none
  beneficiary : Option (BondLaw.Recipient) := none
  earlierDebt : Option (BondLaw.PriorTaxFree) := none
  student : Option (BondLaw.Attendance) := none
  education : Option (BondLaw.EducationalIssue) := none
  classes : Option (List BondLaw.Use × Bool) := none
  district : Option (BondLaw.District) := none
  redevelopment : Option (BondLaw.Revitalization) := none
  tests : Option (BondLaw.SharedTests) := none
  nonprofit : Option (BondLaw.Charity) := none
  rental : Option (BondLaw.FamilyRental) := none
  substantial : Option (BondLaw.Rehabilitation) := none
  liabilities : Option (BondLaw.PriorTaxFree) := none
  organization : Option (BondLaw.Recipient) := none
  issue : Option BondLaw.PrivateCase := none
  deriving Repr, FromJson, ToJson

structure PrivateProgramAmounts where
  principal : Option (Bool × Bool)
  lots : Option (Bool)
  prior : Option (Nat × Nat)
  outlay : Option (Nat × Nat)
  ledger : Option (Nat)
  plant : Option (Nat)
  former : Option (Bool)
  choice : Option (Bool)
  factory : Option (Bool)
  beneficiary : Option (Bool)
  earlierDebt : Option (Nat)
  student : Option (Bool × Nat)
  education : Option (Bool)
  classes : Option (BondLaw.Restriction)
  district : Option (Bool)
  redevelopment : Option (Bool)
  tests : Option (Bool)
  nonprofit : Option (Bool)
  rental : Option (Bool)
  substantial : Option (Bool)
  liabilities : Option (Nat)
  organization : Option (Bool)
  investor : Option MunicipalHolder
  deriving Repr, DecidableEq, ToJson

def financeMunicipals (x : ProgramSources) : PrivateProgramAmounts :=
  { principal := x.principal.map (BondLaw.relatedPrincipal)
    lots := x.lots.map (BondLaw.mustCombine)
    prior := x.prior.map (BondLaw.priorPair)
    outlay := x.outlay.map (BondLaw.capital)
    ledger := x.ledger.map (BondLaw.capitalAccount)
    plant := x.plant.map (BondLaw.production)
    former := x.former.map (BondLaw.earlyIssue)
    choice := x.choice.map (BondLaw.faceAmount)
    factory := x.factory.map (BondLaw.smallBond)
    beneficiary := x.beneficiary.bind (BondLaw.overMaximum false)
    earlierDebt := x.earlierDebt.map (BondLaw.earlierBalance false)
    student := x.student.map (BondLaw.attendance)
    education := x.education.map (BondLaw.tuitionBond)
    classes := x.classes.map (BondLaw.restricted)
    district := x.district.bind (BondLaw.isDistrict)
    redevelopment := x.redevelopment.bind (BondLaw.areaWorks)
    tests := x.tests.map (BondLaw.tests)
    nonprofit := x.nonprofit.map (BondLaw.specialCharity)
    rental := x.rental.map (BondLaw.exemptFamily)
    substantial := x.substantial.map (BondLaw.substantial)
    liabilities := x.liabilities.map (BondLaw.earlierBalance true)
    organization := x.organization.bind (BondLaw.overMaximum true)
    investor := x.issue.bind financeInterest }

def applyFinanceMunicipals (x : ProgramSources) := some (financeMunicipals x)
def borrowedBond (repair : Nat) : ProgramSources :=
  { issue := some (BondLaw.charityInvestor repair), nonprofit := some (BondLaw.charityLoan repair),
    factory := some (BondLaw.lightPlant 400000 2), rental := some (BondLaw.apartment repair) }

theorem substantial_repair_strict :
  (financeMunicipals (borrowedBond 450000)).nonprofit = some false ∧
  (financeMunicipals (borrowedBond 450001)).nonprofit = some true := by decide +kernel

def smallProjectsRows (x : ProgramSources) : TradeRows :=
  let v := financeMunicipals x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)

  List.flatten
    [[[ok (v.factory.any (fun z => z))],
      [cashProjection x.factory (fun z => z.facilityIncludingPermittedPriorRedemptions)],
      [cashProjection x.factory (fun z => z.facilityIncludingPermittedPriorRedemptions)],
      [cashProjection v.prior (fun z => z.1)],
      [ok (x.prior.any (fun z => z.1 == z.2.primaryLocationAtIssue))],
      [ok (x.prior.any (fun z => z.2.sameOrRelatedPrincipalUser))],
      [ok (x.prior.any (fun z => z.2.otherwiseQualifiedUnder144a1OrPredecessor))],
      [cashProjection v.prior (fun z => z.1)],
      [ok (v.principal.any (fun z => z.1))],
      [ok (x.principal.any (fun z => z.lossDisallowed267 || z.lossDisallowed707b))],
      [ok (x.principal.any (fun z => z.controlled1563SubstitutingStrictMajority))],
      [ok (x.choice.any (fun z => z.electedLarger))],
      [ok (v.choice.any (fun z => z))],
      [cashProjection v.ledger (fun z => z)],
      [cashProjection v.outlay (fun z => z.1)],
      [ok (x.outlay.any (fun z => z.2.sameLocalityAtIssueAndCommonUser))],
      [ok (x.outlay.any (fun z => z.2.sameLocalityAtIssueAndCommonUser))],
      [cashProjection v.outlay (fun z => z.1)],
      [cashProjection v.outlay (fun z => z.1)],
      [cashProjection x.outlay (fun z => z.2.casualtyReplacedFairValue)],
      [ok (x.outlay.any (fun z => z.2.requiredByLaterGeneralLawOrRule))],
      [cashProjection v.outlay (fun z => z.2)],
      [ok (x.outlay.any (fun z => z.2.deductibleResearch41b2AiOrIiUnder174A))],
      [cashProjection v.outlay (fun z => z.1)],
      [day (x.ledger.map (fun z => z.atDate.testOn))],
      [ok (x.factory.any (fun z => z.allRefundedQualifyAndWouldContinueIncludingExpenses))],
      [ok (x.ledger.any (fun z => BondLaw.dateGrant z))],
      [ok (x.ledger.any (fun z => BondLaw.dateGrant z))],
      [ok (x.factory.any (fun z => 20*z.familyResidence < z.costs.net))],
      [ok (v.lots.any (fun z => z))],
      [ok (x.lots.any (fun z => z.multistate))],
      [ok (x.lots.any (fun z => z.commonPrincipalIncludingRelated))],
      [ok (v.principal.any (fun z => z.2))],
      [ok (x.principal.any (fun z => z.groupParticipatesFundsOrAssistsIssuance))],
      [ok (x.principal.any (fun z => z.groupProvidesPropertyFranchiseTrademarkOrName))],
      [ok (x.factory.any (fun z => !z.electedLarger && z.otherExclusionSameIssue))],
      [ok (x.factory.any (fun z => 4*z.serviceCost > z.costs.net))],
      [ok (x.factory.any (fun z => 4*z.serviceCost > z.costs.net))],
      [ok (v.classes.any (fun z => z.barsSmall))],
      [ok (v.lots.any (fun z => z))],
      [ok (v.beneficiary.any (fun z => z))]],
     List.replicate 6 [cashProjection v.earlierDebt (fun z => z)],
     [[checkIf x.beneficiary.isSome "Aggregate principal users and related beneficiaries by allocation on first use and substituted interests"],
      [checkIf x.beneficiary.isSome "Aggregate principal users and related beneficiaries by allocation on first use and substituted interests"],
      [ok (v.beneficiary.any (fun z => z))],
      [day (x.beneficiary.map (fun z => z.service))],
      [day (x.beneficiary.map (fun z => z.issued))],
      [checkIf x.beneficiary.isSome "Aggregate principal users and related beneficiaries by allocation on first use and substituted interests"],
      [ok (x.factory.any (fun z => z.depreciableFarmPropertyForOneUserIncludingPrior > 250000))],
      [ok (x.factory.any (fun z => z.depreciableFarmPropertyForOneUserIncludingPrior > 250000))],
      [cashProjection v.prior (fun z => z.2)]],
     List.replicate 3 [ok (v.former.any (fun z => z))],
     [[ok (x.former.any (fun z => z.averageMaturityNoLater147b))],
      [ok (x.former.any (fun z => z.amount ≤ z.outstandingRefunded))],
      [num (x.former.map (fun z => z.daysToPayOff))],
      [ok (v.former.any (fun z => z))],
      [cashProjection v.plant (fun z => z)],
      [cashProjection x.plant (fun z => z.tangibleManufacturingOrProcessing)],
      [cashProjection x.plant (fun z => z.beginningFarmer147c2)],
      [cashProjection v.plant (fun z => z)],
      [cashProjection x.plant (fun z => z.tangibleManufacturingOrProcessing)],
      [cashProjection x.plant (fun z => z.sameSiteDirectAncillary)],
      [cashProjection x.plant (fun z => z.sameSiteDirectAncillary)],
      [ok (x.plant.any (fun z => 4*z.sameSiteDirectAncillary ≤ z.net))],
      [ok (x.plant.any (fun z => z.issued.stamp > 20090217 && z.issued.stamp < 20110101))],
      [cashProjection x.plant (fun z => z.creatingIntangibles197d1Ciii)],
      [cashProjection x.plant (fun z => z.sameSiteFunctionalSubordinate)],
      [ok (v.education.any (fun z => z))],
      [ok (v.education.any (fun z => z))],
      [ok (x.education.any (fun z => BondLaw.federalLoans z))]],
     List.replicate 3 [ok (x.education.any (fun z => z.limitOnStudentTotalAndLoanRate))],
     [[ok (x.education.any (fun z => z.federallyGuaranteed))],
      [ok (x.education.any (fun z => z.mayFinanceWithoutExemptIssue))]],
     List.replicate 3 [ok (x.education.any (fun z => z.specialAllowanceAuthorizedOrWouldBe))],
     [[ok (x.education.any (fun z => BondLaw.stateLoans z))],
      [ok (x.education.any (fun z => 10*min z.non501PrivateUse z.non501PrivatePayment > z.proceeds))],
      [cashProjection x.education (fun z => BondLaw.schoolFinanced z)],
      [countIf x.education.isSome (if x.education.any BondLaw.federalLoans then 90 else 95)],
      [countIf x.education.isSome (if x.education.any BondLaw.federalLoans then 90 else 95)],
      [ok (v.student.any (fun z => z.1))],
      [ok (x.student.any (fun z => z.residesWhereVolumeDerived))],
      [ok (x.student.any (fun z => z.attendsInstitutionWhereVolumeDerived))],
      [ok (x.education.any (fun z => z.discriminatesOnUSInstitutionLocation))]],
     List.replicate 3 [ok (v.redevelopment.any (fun z => z))],
     List.replicate 3 [ok (x.redevelopment.any (fun z => z.stateLawAndPlanBeforeIssue))],
     [[ok (x.redevelopment.any (fun z => z.primarilySecuredByGeneralTaxes))],
      [cashProjection x.redevelopment (fun z => z.exclusivelyReservedAssessmentIncreases)]],
     List.replicate 4 [ok (x.redevelopment.any (fun z => z.allPrivateTransfersFromGovernmentAtFairValue))],
     [[ok (v.district.any (fun z => z))]],
     List.replicate 3 [ok (v.redevelopment.any (fun z => z))],
     [[cashProjection x.redevelopment (fun z => z.eligibleGovernmentEminentDomainAcquisition)],
      [cashProjection x.redevelopment (fun z => z.clearancePreparationOfThatLand)],
      [cashProjection x.redevelopment (fun z => z.rehabOnlyNoEnlargementOrNewBuilding)],
      [cashProjection x.redevelopment (fun z => z.relocationOfOccupants)],
      [ok (v.redevelopment.any (fun z => z))],
      [ok (v.district.any (fun z => z))],
      [ok (v.district.any (fun z => z))],
      [ok (x.district.any (fun z => z.designatedByLocalGovernmentOnSubstantialBlight))]],
     List.replicate 3 [ok (x.district.any (fun z => !BondLaw.sumTooLarge z))],
     [[num (x.district.map (fun z => z.acresInThousandths))],
      [ok (x.district.any (fun z => 4*z.mostToRelatedGroupExceptTemporaryDeveloper ≤ z.financedArea))],
      [ok (x.redevelopment.any (fun z => z.comparableFeesSameTypeSameJurisdictionWhileOutstanding))],
      [ok (x.redevelopment.any (fun z => z.comparableFeesSameTypeSameJurisdictionWhileOutstanding))],
      [ok (x.redevelopment.any (fun z => z.samePropertyAssessmentMethodsAndRatesWhileOutstanding))],
      [ok (x.redevelopment.any (fun z => z.samePropertyAssessmentMethodsAndRatesWhileOutstanding))],
      [ok (x.redevelopment.any (fun z => 4*z.services144or147 ≤ z.net))],
      [ok (x.redevelopment.any (fun z => 4*z.services144or147 ≤ z.net))],
      [ok (v.classes.any (fun z => z.barsArea))],
      [num (x.district.map (fun z => z.financedArea))],
      [ok (v.tests.any (fun z => z))]]]

def charityBorrowingRows (x : ProgramSources) : TradeRows :=
  let v := financeMunicipals x
  let ok (b : Bool) := traceIf b "Applicable"

  List.flatten
    [[[ok (v.nonprofit.any (fun z => z))],
      [ok (x.nonprofit.any (fun z => z.allGovernmentOr501c3))],
      [ok (x.nonprofit.any (fun z => !z.otherTestsStillPrivateAfter501c3Adjustment))],
      [cashProjection x.nonprofit (fun z => z.refiguredPrivateUseIncludingUnrelated)],
      [ok (x.nonprofit.any (fun z => 20*min z.refiguredPrivateUseIncludingUnrelated z.refiguredPaymentsOrSecurity ≤ z.net))],
      [ok (v.organization.any (fun z => z))]],
     List.replicate 9 [cashProjection v.liabilities (fun z => z)],
     [[ok (x.liabilities.any (fun z => Issue.percentAtLeast 90 z.hospitalUse z.net))],
      [ok (v.organization.any (fun z => z))],
      [ok (v.organization.any (fun z => z))],
      [ok (x.nonprofit.any (fun z => z.issued.stamp > 19970805 && Issue.percentAtLeast 95 z.capitalAfterAugust5in1997 z.net))],
      [ok (x.nonprofit.any (fun z => Issue.percentAtLeast 95 z.hospital z.net))],
      [ok (v.rental.any (fun z => z))],
      [ok (v.rental.any (fun z => z))],
      [ok (x.rental.any (fun z => BondLaw.firstUse z))],
      [ok (x.rental.any (fun z => z.qualifies142d))],
      [ok (v.substantial.any (fun z => z))],
      [ok (x.rental.any (fun z => BondLaw.firstUse z))],
      [ok (x.rental.any (fun z => z.replacedInitialTaxableFinancingWithinReasonablePeriod))],
      [ok (x.rental.any (fun z => z.replacedInitialTaxableFinancingWithinReasonablePeriod))],
      [ok (x.rental.any (fun z => z.replacementReasonablyExpectedInitially))],
      [ok (x.rental.any (fun z => z.replacedInitialTaxableFinancingWithinReasonablePeriod))],
      [ok (x.rental.any (fun z => BondLaw.firstUse z))],
      [ok (x.rental.any (fun z => z.stateOrLocalProgramExistedAtFirstUse))]],
     List.replicate 3 [ok (x.rental.any (fun z => z.thisIsFirstExemptIssue))],
     [[ok (v.substantial.any (fun z => z))],
      [ok (v.substantial.any (fun z => z))],
      [ok (x.nonprofit.any (fun z => z.electsOut && z.alternateFacilityOrRedevelopmentUnder146))],
      [ok (x.nonprofit.any (fun z => z.electsOut))],
      [ok (x.nonprofit.any (fun z => z.alternateFacilityOrRedevelopmentUnder146))]]]

def municipalCreditsCalcRule (k : String) (x : ProgramSources) : Option (Resolution PrivateProgramAmounts) := do
  guard (["US:144","US:145"].contains k)
  let r ← applyFinanceMunicipals x
  return .onlyWhen true r r

theorem municipalCreditsCalc_exact (k : String) (x : ProgramSources) (r : PrivateProgramAmounts) :
    resolve (municipalCreditsCalcRule k) x = some r ↔ permits (municipalCreditsCalcRule k) x r :=
  prescribed_effect _ _ _

inductive MunicipalCreditsQuestion where
  | smallProjects (facts : ProgramSources)
  | charityBorrowing (facts : ProgramSources)
  deriving Repr, ToJson, FromJson

def municipalCreditsPlan : MunicipalCreditsQuestion → Plan TradeEffect
  | .smallProjects x => ⟨"US:144",smallProjectsRows x⟩
  | .charityBorrowing x => ⟨"US:145",charityBorrowingRows x⟩

abbrev municipalCreditsRule := readPlan municipalCreditsPlan
theorem municipalCredits_cases (k : String) (x : MunicipalCreditsQuestion) (v : Judgments TradeEffect) :
    resolve (municipalCreditsRule k) x = some v ↔ permits (municipalCreditsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
