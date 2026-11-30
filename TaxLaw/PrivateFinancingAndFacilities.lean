import TaxLaw.MarketEntries
import TaxLaw.IncomeBeforeMinimum
import TaxLaw.BondReturn
import TaxLaw.ElectionContinuityForS
import TaxLaw.TribalPurposeAndCatch

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
structure InvestorEarnings where
   qualifies : Bool
   net : Nat
   nonpublic : Bool
   fourths : Nat
   volume : Bool
   common : Bool
   arbitrage : Bool
   documentation : Bool
   federalInterest : Nat
   stateInterest : Nat
   preference : Nat
   operatorPenalty : Nat
   taxes : Int × Int
   deriving Repr, DecidableEq, ToJson

def investorReturn (t : Issue.Subscription) : Option InvestorEarnings := do
   let r ← (Issue.investor t).toOption
   return ⟨r.classMet,r.netProceeds,r.privateActivity,r.chargeableFourths,r.volumeOK,r.sharedOK,
     r.arbitrage,r.paperworkOK,r.federalTaxable,r.stateTaxable,r.federalPreference,
     r.separateOperatorPenalty,portfolioTaxes r.owner⟩

def resourceClass : FinancingLaw.Resource → Nat
  | .water .. => 4 | .thermal .. => 9 | .hazardous .. => 10
  | .rail .. => 11 | .hydro .. => 12

def bondQualifyingCode : Alt.Purpose → Nat
  | .unqualified => 0 | .exemptFacility .. => 1 | .mortgage => 2
  | .veteranMortgage => 3 | .smallIssue => 4 | .studentLoan => 5 | .redevelopment => 6 | .charity501c3 => 7

structure PrivateIssuance where
  privateBonds : Option (Alt.Bond) := none
  usage : Option (FinancingLaw.Character) := none
  older : Option (FinancingLaw.PriorIssue) := none
  annex : Option (FinancingLaw.Service) := none
  output : Option (FinancingLaw.Utility) := none
  alone : Option (Alt.PrivateUse) := none
  elect : Option (FinancingLaw.Development) := none
  period : Option (FinancingLaw.RentalClock) := none
  pay : Option (FinancingLaw.BasePay) := none
  students : Option (FinancingLaw.StudentTenancy) := none
  median : Option (FinancingLaw.AreaGross) := none
  renewal : Option (FinancingLaw.Continuing) := none
  rent : Option (FinancingLaw.GrossRent) := none
  skewed : Option (FinancingLaw.Skewed) := none
  annual : Option (FinancingLaw.Operator) := none
  repair : Option (FinancingLaw.Repair) := none
  facility : Option (Issue.Project × Nat × Nat) := none
  leased : Option (FinancingLaw.GovernmentLease) := none
  spaceport : Option (FinancingLaw.Space) := none
  ancillary : Option (FinancingLaw.Adjunct) := none
  power : Option (FinancingLaw.Power) := none
  mandate : Option (FinancingLaw.Transmission) := none
  resource : Option (FinancingLaw.Resource) := none
  school : Option (FinancingLaw.School) := none
  schoolPool : Option (FinancingLaw.SchoolPool) := none
  nomination : Option (FinancingLaw.Green) := none
  green : Option (FinancingLaw.AwardsGreen) := none
  completed : Option (FinancingLaw.CompleteGreen) := none
  ruralState : Option (FinancingLaw.RuralState) := none
  financing : Option (FinancingLaw.Infrastructure) := none
  highway : Option (FinancingLaw.Transport) := none
  broadband : Option (FinancingLaw.AccessProject) := none
  material : Option (FinancingLaw.Feed) := none
  emissions : Option (FinancingLaw.Emission) := none
  capture : Option (FinancingLaw.Capture) := none
  investor : Option Issue.Subscription := none
  deriving Repr, FromJson, ToJson

structure SpecialIssues where
  privateBonds : Option (Bool × Bool × Bool)
  usage : Option (FinancingLaw.PurposeShares)
  older : Option (Nat)
  annex : Option (Bool)
  output : Option (Nat)
  alone : Option (Bool)
  elect : Option (Bool)
  period : Option (Nat × Nat)
  pay : Option (Nat)
  students : Option (Bool)
  median : Option (Nat)
  renewal : Option (Bool)
  rent : Option (Bool)
  skewed : Option (Bool)
  annual : Option (Bool × Bool × Nat)
  repair : Option (Bool)
  facility : Option Alt.Purpose
  leased : Option (Bool)
  spaceport : Option (Bool × Bool)
  ancillary : Option (Bool × Bool)
  power : Option (Bool × Bool)
  mandate : Option (Bool × Bool)
  resource : Option (Bool)
  school : Option (Bool)
  schoolPool : Option (Nat × Bool)
  nomination : Option (Bool)
  green : Option (Bool)
  completed : Option (Bool × Bool)
  ruralState : Option (Bool)
  financing : Option (Bool)
  highway : Option (Bool × Bool × Bool)
  broadband : Option (Bool)
  material : Option (Bool × Bool × Bool × Bool)
  emissions : Option (Bool)
  capture : Option (Nat)
  investor : Option InvestorEarnings
  deriving Repr, DecidableEq, ToJson

def exemptFacilityDecision (x : PrivateIssuance) : SpecialIssues :=
  let review (f : Issue.Project) (stamp : Nat) : Issue.Project :=
    let id := Issue.classNumber f.kind
    let capture := if id == 17 then (x.capture.bind FinancingLaw.allowableCapture).getD f.qualifiedCosts else f.qualifiedCosts
    let subtest := match f.kind with
      | .spaceport => x.spaceport.all (fun a => a.issued.stamp == stamp && FinancingLaw.openSpace a)
      | .residential .. => x.elect.all FinancingLaw.allocation142 && x.repair.all (fun a => FinancingLaw.corrected a == some true)
      | .power => x.power.all (fun a => a.issued.stamp == stamp &&
          (FinancingLaw.powerTests a).any (fun z => z.2 && (z.1 || x.mandate.any (fun m => (FinancingLaw.localRemedy m).1))))
      | .education => x.school.all FinancingLaw.privateSchoolFacility && x.schoolPool.all (fun u => (FinancingLaw.schoolLimit u).2)
      | .green => x.green.all FinancingLaw.nationalGreen && x.completed.all (fun u => (FinancingLaw.certification u).1)
      | .highway => x.highway.all (fun u => (FinancingLaw.transportFunding u).1 && (FinancingLaw.transportFunding u).2.1)
      | .broadband => x.broadband.all FinancingLaw.connects
      | .carbon => x.capture.all (fun a => (FinancingLaw.allowableCapture a).isSome)
      | _ => x.resource.all (fun a => id != resourceClass a || FinancingLaw.powered a)
    let volume := if id == 14 || id == 15 then x.financing.all
      (fun a => a.issueDate.stamp == stamp && a.greenInsteadOfHighway == (id == 14) &&
         FinancingLaw.nationalInvestment a == some true) else true
    { f with
       remainingClassRequirementsMet := f.remainingClassRequirementsMet && subtest && volume,
       qualifiedCosts := min f.qualifiedCosts capture }
  let investment := x.investor.map (fun s => {s with facility := review s.facility s.issued.stamp})
  let direct := x.privateBonds.orElse fun _ => investment.map Issue.debt
  let facility := (x.facility.map (fun a => Issue.qualifies (review a.1 a.2.1) a.2.1 a.2.2)).orElse
    fun _ => investment.map Issue.purpose
  { privateBonds := direct.map FinancingLaw.kind141
    usage := x.usage.bind (FinancingLaw.allCategories)
    older := x.older.map (FinancingLaw.earlierExposure)
    annex := x.annex.map (FinancingLaw.qualifiesAnnex)
    output := x.output.map (FinancingLaw.utilityCost)
    alone := x.alone.map (FinancingLaw.isolated)
    elect := x.elect.map (FinancingLaw.allocation142)
    period := x.period.bind (FinancingLaw.rentalWindow)
    pay := x.pay.map (FinancingLaw.tenantResources)
    students := x.students.map (FinancingLaw.protectedStudent)
    median := x.median.map (FinancingLaw.medianGross)
    renewal := x.renewal.map (FinancingLaw.keepEligible)
    rent := x.rent.bind (FinancingLaw.modest)
    skewed := x.skewed.map (FinancingLaw.deepQualification)
    annual := x.annual.map (FinancingLaw.operatorDuties)
    repair := x.repair.bind (FinancingLaw.corrected)
    facility := facility
    leased := x.leased.map (FinancingLaw.treatAsOwner false)
    spaceport := x.spaceport.map (FinancingLaw.useSpace)
    ancillary := x.ancillary.map (FinancingLaw.siteEffects)
    power := x.power.bind (FinancingLaw.powerTests)
    mandate := x.mandate.map (FinancingLaw.localRemedy)
    resource := x.resource.map (FinancingLaw.powered)
    school := x.school.map (FinancingLaw.privateSchoolFacility)
    schoolPool := x.schoolPool.map (FinancingLaw.schoolLimit)
    nomination := x.nomination.map (FinancingLaw.mayDesignate)
    green := x.green.map (FinancingLaw.nationalGreen)
    completed := x.completed.map (FinancingLaw.certification)
    ruralState := x.ruralState.map (FinancingLaw.ruralState)
    financing := x.financing.bind (FinancingLaw.nationalInvestment)
    highway := x.highway.map (FinancingLaw.transportFunding)
    broadband := x.broadband.map (FinancingLaw.connects)
    material := x.material.map (FinancingLaw.material)
    emissions := x.emissions.map (FinancingLaw.industrial)
    capture := x.capture.bind (FinancingLaw.allowableCapture)
    investor := investment.bind investorReturn }

def applyExemptFacilityDecision (x : PrivateIssuance) := some (exemptFacilityDecision x)
def launchIssue (day : Nat) : PrivateIssuance :=
  { investor := some (Issue.space day) }

theorem launch_class_after_enactment :
    (exemptFacilityDecision (launchIssue 4)).facility = some .unqualified ∧
    (exemptFacilityDecision (launchIssue 5)).facility = some (.exemptFacility 0) := by decide +kernel

def privateIssueRows (x : PrivateIssuance) : TradeRows :=
  let v := exemptFacilityDecision x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let direct := x.privateBonds.orElse fun _ => x.investor.map (fun q => { Issue.debt q with purpose := if v.investor.any InvestorEarnings.qualifies then Alt.Purpose.exemptFacility 0 else Alt.Purpose.unqualified })
  let uses := direct.map Alt.Bond.uses
  let test (p : Alt.PrivateUse → Bool) := ok (uses.any p)
  let amt (p : Alt.PrivateUse → Nat) := cashProjection uses (fun z => p z)
  let cls (i : Nat) := ok (direct.any (fun q => bondQualifyingCode q.purpose == i))

  List.flatten
    [[[ok (v.privateBonds.any (fun z => z.1))],
      [test (fun p => 10*Alt.nonqualified p > p.proceeds)],
      [amt Alt.PrivateUse.privateUse],
      [amt Alt.PrivateUse.paymentOrSecurity],
      [test (fun p => Alt.loanOrOutput p.privateLoansNotExcepted p.proceeds)],
      [amt Alt.PrivateUse.privateUse],
      [amt Alt.PrivateUse.paymentOrSecurity]],
     List.replicate 3 [ok (x.usage.any (fun z => z.privateUsePropertyOrPaymentSecuresDebt))],
     [[ok (x.usage.any (fun z => z.debtServicedFromPrivatePropertyOrLoan))]],
     List.replicate 3 [test (fun p => 20*min (Alt.disparate p) p.disproportionateSecurity > p.proceeds)],
     [[amt Alt.PrivateUse.unrelatedPrivate],
      [amt (fun p => Alt.disparate p-p.unrelatedPrivate)],
      [amt Alt.PrivateUse.disproportionateSecurity],
      [amt (fun p => Alt.disparate p-p.unrelatedPrivate)],
      [amt (fun p => (p.relatedPrivateAndGovernment.map Prod.fst).sum)],
      [amt (fun p => (p.relatedPrivateAndGovernment.map Prod.snd).sum)],
      [test (fun p => 20*p.outputExcludingWater ≥ p.proceeds && Alt.nonqualified p > 15000000-p.priorIssueNonqualifiedSameProject)],
      [val uses.isSome 15000000],
      [cashProjection v.older (fun z => z)],
      [cashProjection v.older (fun z => z)]],
     List.replicate 3 [amt Alt.nonqualified],
     [[test (fun p => Alt.nonqualified p > p.allocatedExcessVolumeCap+15000000)],
      [ok (v.usage.any (fun z => !z.governmentUse))],
      [ok (x.usage.any (fun z => z.naturalPerson))],
      [ok (x.usage.any (fun z => z.co2SaleByGovernmentOwnedQualifiedCaptureFacility))],
      [ok (v.usage.any (fun z => z.governmentUse))],
      [amt Alt.nonqualified],
      [amt Alt.PrivateUse.privateUse],
      [amt Alt.PrivateUse.paymentOrSecurity],
      [ok (x.usage.any (fun z => z.electedAsSeparateQualified501c3Portion))]],
     List.replicate 3 [test (fun p => Alt.loanOrOutput p.privateLoansNotExcepted p.proceeds)],
     [[ok (v.usage.any (fun z => z.privateLoan))],
      [ok (x.usage.any (fun z => z.generalTaxOrAssessmentForSpecificEssentialGovernmentFunction))],
      [ok (x.usage.any (fun z => z.nonpurposeInvestment))],
      [ok (x.usage.any (fun z => z.qualifiedGasContract))]],
     List.replicate 3 [test Alt.outputAcquisition],
     List.replicate 3 [cashProjection v.output (fun z => z)],
     [[num (x.output.map (fun z => z.consumedInQualifiedAndQualifyingAnnexedAreas))],
      [num (x.output.map (fun z => z.consumedInQualifiedAndQualifyingAnnexedAreas))],
      [ok (x.annex.any (fun z => z.entireRelevantAreaServedWithSameOutputForTenYearsIgnoringPre19871014))],
      [ok (x.annex.any (fun z => z.entireRelevantAreaServedWithSameOutputForTenYearsIgnoringPre19871014))],
      [ok (v.annex.any (fun z => z))],
      [ok (x.annex.any (fun z => z.contiguousGeneralAnnexation))],
      [ok (x.annex.any (fun z => z.annexedOpenToEntirePublic))],
      [ok (x.annex.any (fun z => 10*z.annexedArea ≤ z.previousYearEndServiceAreaIncludingEarlierQualifiedAnnexations))],
      [ok (x.annex.any (fun z => 10*z.acquiredAndOtherQualifyingCapacityForAnnexation ≤ z.priorYearEndSameTypeCapacity))]],
     List.replicate 3 [ok (v.annex.any (fun z => z))],
     [[ok (x.output.any (fun z => z.convertedToNonOutput))],
      [ok (x.output.any (fun z => z.convertedToNonOutput))],
      [ok (x.output.any (fun z => z.nuclearOutputFunction))]],
     List.replicate 3 [ok (v.alone.getD false || v.privateBonds.any fun u => u.2.2)],
     [[ok (x.output.any (fun z => z.priorNonGovernmentOutputUseOrHoldingFrom19871014))],
      [ok (x.output.any (fun z => z.exemptFrom148b2PrepaidGasOrElectricity))],
      [ok (v.privateBonds.any (fun z => z.2.1))],
      [ok (v.privateBonds.any (fun z => z.2.1))],
      [cls 1],
      [cls 2],
      [cls 3],
      [cls 4],
      [cls 5],
      [cls 6],
      [cls 7],
      [ok (v.investor.any (fun z => z.volume))],
      [ok (v.investor.any (fun z => z.common))]]]

def purposeFacilityRows (x : PrivateIssuance) : TradeRows :=
  let v := exemptFacilityDecision x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let issued := (x.facility.map (fun t => t.1)).orElse fun _ => x.investor.map Issue.Subscription.facility
  let cat (k : Nat) := traceIf (issued.any fun z => Issue.classNumber z.kind == k) (if v.facility.any (· != .unqualified) then "Class met" else "Outside exemption")
  let resource (k : Nat) := ok (x.resource.any (fun q => resourceClass q == k && FinancingLaw.powered q))
  let carbon (u : FinancingLaw.CarbonSource) := ok (x.emissions.any (fun q => q.emissionsIncludingFugitive.contains u))
  let space (k : FinancingLaw.SiteUse) := ok (x.spaceport.any (fun z => z.useOfSite == k))

  List.flatten
    [[[ok (v.facility.any (fun z => z != .unqualified))],
      [cat 1],
      [cat 2],
      [cat 3],
      [cat 4],
      [cat 5],
      [cat 6],
      [cat 7],
      [cat 8],
      [cat 9],
      [cat 10],
      [cat 11],
      [cat 12],
      [cat 13],
      [cat 14],
      [cat 15],
      [cat 16],
      [cat 17],
      [ok (issued.any Issue.Project.allGovernmentOwned)],
      [ok (issued.any Issue.Project.allGovernmentOwned)]],
     List.replicate 6 [ok (v.leased.any (fun z => z))],
     List.replicate 3 [ok (x.ancillary.any (fun z => z.office && z.onPremisesDailyOperationsExceptDeMinimis))],
     [[ok (v.ancillary.any (fun z => z.2))],
      [ok (v.ancillary.any (fun z => z.2))],
      [ok (v.ancillary.any (fun z => z.1))],
      [ok (x.ancillary.any (fun z => z.lodging))],
      [ok (x.ancillary.any (fun z => z.retailTooLargeForPassengersAndEmployees))],
      [ok (x.ancillary.any (fun z => z.passengerOrGeneralOutsideTerminalRetailExcludingParking))],
      [ok (x.ancillary.any (fun z => z.officeForNonGovernmentNonAuthorityWorkers))],
      [ok (x.ancillary.any (fun z => z.industrialOrManufacturing))],
      [ok (v.elect.any (fun z => z))],
      [ok (v.elect.any (fun z => z))],
      [ok (x.elect.any (fun z => z.fiftyPctIncome))],
      [ok (x.elect.any (fun z => !z.fiftyPctIncome))],
      [ok (x.elect.any (fun z => z.residentialRentalApartFromMixedUseOrSingleRoom))],
      [num (v.period.map (fun z => z.1))],
      [num (v.period.map (fun z => z.1))]],
     List.replicate 3 [num (v.period.map (fun z => z.2))],
     [[cashProjection v.pay (fun z => z)],
      [cashProjection v.pay (fun z => z)]],
     List.replicate 3 [ok (x.pay.any (fun z => z.inOrAdjacentCounty))],
     [[ok (x.pay.any (fun z => z.assignedToInstallationJune12008 ≥ 1000 && 5*z.assignedToBasedUnitsJune12008 ≥ 6*z.assignedToBasedUnitsDec312005))],
      [ok (v.students.any (fun z => z))],
      [ok (v.students.any (fun z => z))]],
     List.replicate 4 [cashProjection v.median (fun z => z)],
     [[ok (x.median.any (fun z => z.increasedByHudHarmlessIn2007or08))],
      [ok (x.median.any (fun z => z.increasedByHudHarmlessIn2007or08))],
      [ok (v.annual.any (fun z => z.2.1))],
      [ok (v.annual.any (fun z => z.2.1))],
      [ok (v.renewal.any (fun z => z))],
      [ok (v.renewal.any (fun z => z))]],
     List.replicate 3 [ok (x.renewal.any (fun z => z.deepRentSkewProject))],
     [[ok (v.skewed.any (fun z => z))],
      [ok (x.skewed.any (fun z => 100*z.actuallyAt40Pct ≥ 15*z.lowIncomeRequired))],
      [ok (v.rent.any (fun z => z))],
      [ok (v.rent.any (fun z => z))],
      [num (x.skewed.map (fun z => z.lowIncomeRequired))],
      [num (x.skewed.map (fun z => z.lowIncomeRequired))],
      [cashProjection x.rent (fun z => FinancingLaw.imputedRent z)],
      [cashProjection x.rent (fun z => z.housingAssistance8)],
      [cashProjection x.rent (fun z => z.utilityAllowance)]],
     List.replicate 3 [cashProjection x.renewal (fun z => z.applicableIncomeLimit)],
     [[ok (x.elect.any (fun z => FinancingLaw.metropolis z))],
      [cashProjection v.annual (fun z => z.2.2)]],
     List.replicate 3 [resource 4],
     List.replicate 4 [ok (v.power.any (fun z => z.1))],
     List.replicate 4 [ok (v.mandate.any (fun z => z.1))],
     List.replicate 5 [ok (v.power.any (fun z => z.2))],
     List.replicate 11 [ok (v.mandate.any (fun z => z.2))],
     List.replicate 5 [resource 9],
     List.replicate 5 [resource 10],
     List.replicate 6 [resource 11],
     List.replicate 6 [resource 12],
     List.replicate 3 [ok (v.school.any (fun z => z))],
     List.replicate 5 [ok (x.school.any (fun z => z.privateForProfitOwnerWithLocalOrStateEducationPact && z.transferAtEndForNothingFurther))],
     List.replicate 5 [ok (x.school.any (fun z => z.schoolBuildingRelatedSubordinateOr168Property))],
     List.replicate 5 [cashProjection v.schoolPool (fun z => z.1)],
     [[ok (v.nomination.any (fun z => z))]],
     List.replicate 6 [ok (v.green.any (fun z => z))],
     [[ok (v.nomination.any (fun z => z))],
      [num (x.nomination.map (fun z => z.stateOr1393a5LocalNominationDays))],
      [ok (x.nomination.any (fun z => z.governmentWrittenAssurance))],
      [ok (v.nomination.any (fun z => z))]],
     List.replicate 4 [num (x.nomination.map (fun z => z.leedRegisteredExpectedWithStatutoryWoodPoints))],
     [[ok (x.nomination.any (fun z => z.qualifyingBrownfield))],
      [cashProjection x.nomination (fun z => z.publicResourcesIncludingNoncashAndTaxBenefits)]],
     List.replicate 3 [ok (x.nomination.any (fun z => z.buildingSqFt ≥ 1000000 || z.acres ≥ 20))],
     List.replicate 4 [ok (x.nomination.any (fun z => z.describesPVofInterestSavingsGoingToFeaturesStandardsOrBrownfield))],
     [[ok (x.nomination.any (fun z => z.professionalSportsStadiumOrArena))],
      [num (x.nomination.map (fun z => z.permanentFTE))]],
     List.replicate 6 [ok (x.nomination.any (fun z => z.proposalDemonstratesDesignAndEconomicAnalysisAndFourEnergyMeasures))],
     [[ok (v.completed.any (fun z => z.2))]],
     List.replicate 7 [ok (v.ruralState.any (fun z => z))],
     List.replicate 8 [ok (x.financing.any (fun z => z.greenInsteadOfHighway && v.financing.getD false))],
     List.replicate 4 [ok (v.highway.any (fun z => z.1))],
     List.replicate 3 [ok (x.financing.any (fun z => !z.greenInsteadOfHighway && v.financing.getD false))],
     [[ok (v.highway.any (fun z => z.2.1))]],
     List.replicate 5 [ok (x.financing.any (fun z => !z.greenInsteadOfHighway && v.financing.getD false))],
     [[ok (v.broadband.any (fun z => z))],
      [ok (x.broadband.any (fun z => z.residentialHouseholdsAndLackingFixedTerrestrial25down3up.all FinancingLaw.underserved))],
      [ok (x.broadband.any (fun z => z.deliveredOnlyToResidentialAndCommercial))],
      [ok (x.broadband.any (fun z => z.lowestMbpsDown ≥ 100 && z.lowestMbpsUp ≥ 20))],
      [ok (x.broadband.any (fun z => Issue.percentAtLeast 90 z.locationsPreviouslyWithout25down3up z.locationsProvided))],
      [ok (v.broadband.any (fun z => z))],
      [ok (x.broadband.any (fun z => z.everyProviderReceivedScopeAndGigabitCapabilityRequestBeforeIssue))],
      [ok (x.broadband.any (fun z => z.everyProviderReceivedScopeAndGigabitCapabilityRequestBeforeIssue))],
      [ok (x.broadband.any (fun z => z.leastDaysAllowedToRespondBeforeIssue ≥ 90))],
      [cashProjection v.capture (fun z => z)],
      [ok (x.capture.any (fun z => z.installedForSpecifiedCaptureUsesOrIntegralQualifyingSynthesisGas))],
      [ok (x.capture.any (fun z => z.directAir45Q))],
      [ok (v.material.any (fun z => z.2.2.2))]],
     List.replicate 3 [ok (x.capture.any (fun z => z.installedForSpecifiedCaptureUsesOrIntegralQualifyingSynthesisGas))],
     [[ok (v.material.any (fun z => z.2.2.2))]],
     List.replicate 5 [ok (v.material.any (fun z => z.1))],
     [[ok (v.material.any (fun z => z.2.1))],
      [ok (v.emissions.any (fun z => z))],
      [carbon .combustion],
      [carbon .gasification],
      [carbon .bioindustrial],
      [carbon .fermentation],
      [ok (v.emissions.any (fun z => z))],
      [carbon .chemicals],
      [carbon .fertilizers],
      [carbon .glass],
      [carbon .steel],
      [carbon .petroleumResidues],
      [carbon .forestProducts],
      [carbon .agriculture],
      [carbon .transportationLiquidFuels],
      [ok (x.emissions.any (fun z => z.airSeparation))],
      [ok (x.emissions.any (fun z => z.geologicalRawGasOrMixedProductionTreatmentTransportOrSeparation))],
      [ok (x.emissions.any (fun z => z.airSeparation))],
      [ok (x.emissions.any (fun z => !z.qualifyingGasificationEquipment))],
      [ok (x.emissions.any (fun z => !z.necessaryOxyFuelComponent))],
      [ok (v.material.any (fun z => z.2.2.1))],
      [ok (v.material.any (fun z => z.2.2.1))]],
     List.replicate 4 [ok (x.emissions.any (fun z => z.geologicalRawGasOrMixedProductionTreatmentTransportOrSeparation))],
     [[cashProjection v.capture (fun z => z)],
      [cashProjection v.capture (fun z => z)],
      [fractionProjection x.capture (fun z => (z.coveredSourcesAnnualDesignedGeologicalStorage,z.coveredSourcesOtherwiseReleasedAnnual))]],
     List.replicate 3 [num (x.capture.map (fun z => z.coveredSourcesAnnualDesignedGeologicalStorage))],
     [[num (x.capture.map (fun z => z.coveredSourcesOtherwiseReleasedAnnual))],
      [fractionProjection x.capture (fun z => (z.coveredSourcesAnnualDesignedGeologicalStorage,z.coveredSourcesOtherwiseReleasedAnnual))],
      [cashProjection x.capture (fun z => z.eligibleCostAccordingToGuidance)],
      [ok (v.spaceport.any (fun z => z.1))],
      [space .assemblyOrRepairIncludingComponents],
      [space .flightControl],
      [space .launchAndReentry],
      [space .loadingPeopleOrPayload]],
     List.replicate 5 [ok (v.spaceport.any (fun z => z.1))],
     [[ok (v.spaceport.any (fun z => z.2))]]]

def exemptIssuesCalcRule (k : String) (x : PrivateIssuance) : Option (Resolution SpecialIssues) := do
  guard (["US:141","US:142"].contains k)
  let r ← applyExemptFacilityDecision x
  return .onlyWhen true r r

theorem exemptIssuesCalc_exact (k : String) (x : PrivateIssuance) (r : SpecialIssues) :
    resolve (exemptIssuesCalcRule k) x = some r ↔ permits (exemptIssuesCalcRule k) x r :=
  prescribed_effect _ _ _

inductive ExemptIssuesQuestion where
  | privateIssue (facts : PrivateIssuance)
  | purposeFacility (facts : PrivateIssuance)
  deriving Repr, ToJson, FromJson

def exemptIssuesPlan : ExemptIssuesQuestion → Plan TradeEffect
  | .privateIssue x => ⟨"US:141",privateIssueRows x⟩
  | .purposeFacility x => ⟨"US:142",purposeFacilityRows x⟩

abbrev exemptIssuesRule := readPlan exemptIssuesPlan
theorem exemptIssues_cases (k : String) (x : ExemptIssuesQuestion) (v : Judgments TradeEffect) :
    resolve (exemptIssuesRule k) x = some v ↔ permits (exemptIssuesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
