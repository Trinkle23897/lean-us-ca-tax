import TaxLaw.MarketEntries
import TaxLaw.BorrowedMunicipals

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
def classifySpaceBacking (issued : Option California.Date) (earlier : Option Bool)
    (q : BondLaw.Provider) : Option BondLaw.Provider :=
  if q != .rentOrChargeForSpaceportUseOnly || issued.any (fun t => t.valid && t.stamp > 20250704)
  then some q else earlier.map (fun us => if us then .usAgency else .otherNonFederal)

structure MunicipalInformation where
  ok : Option (Issue.Compliance) := none
  books : Option (BondLaw.Registration) := none
  guarantee : Option (BondLaw.FederalBacking) := none
  backer : Option (BondLaw.Provider) := none
  outside : Option (BondLaw.OutsideAuthority) := none
  calendar : Option (California.Date) := none
  filing : Option (BondLaw.Notice) := none
  ultimate : Option (BondLaw.Pool) := none
  water : Option (BondLaw.LoanPlan) := none
  hedged : Option (BondLaw.Hedge) := none
  renew : Option (BondLaw.Renewal) := none
  definitions : Option (BondLaw.BondTerms) := none
  absence : Option (BondLaw.Absent) := none
  failedYear : Option (BondLaw.LapsedRental) := none
  remedied : Option (BondLaw.Remedy × Nat × Bool) := none
  useChange : Option (BondLaw.ChangeOfUse) := none
  notes : Option (BondLaw.EducationIssuer) := none
  seniority : Option (BondLaw.Senior) := none
  board : Option (BondLaw.Conversion) := none
  duration : Option (BondLaw.RelatedPeriod) := none
  brigade : Option (BondLaw.ResponseArea) := none
  privately : Option (BondLaw.ResponseArea × Bool × Bool) := none
  issue : Option BondLaw.PrivateCase := none
  earlierSpaceBacking : Option Bool := none
  deriving Repr, FromJson, ToJson

structure InterestConditions where
  ok : Option Bool
  books : Option Bool
  guarantee : Option Bool
  backer : Option Bool
  outside : Option (Bool × Bool)
  calendar : Option California.Date
  filing : Option (List BondLaw.Information)
  ultimate : Option (Nat)
  water : Option (Bool)
  hedged : Option (Bool × Bool)
  renew : Option (Bool)
  definitions : Option (BondLaw.Labels)
  absence : Option (Nat)
  failedYear : Option (Bool)
  remedied : Option (Bool)
  useChange : Option (Nat × Option Nat)
  notes : Option (Bool)
  seniority : Option (Bool × Nat)
  board : Option (Bool)
  duration : Option (Bool)
  brigade : Option (Bool)
  privately : Option (Bool)
  issuerDecision : Option MunicipalHolder
  deriving Repr, DecidableEq, ToJson

def inspectDebtUse (x : MunicipalInformation) : InterestConditions :=
  let issued := (x.filing.map BondLaw.Notice.issued).orElse fun _ => x.calendar
  let provider := classifySpaceBacking issued x.earlierSpaceBacking
  let backing := x.guarantee.bind fun b => do
    let direct ← b.directOrIndirectIncludingPartial.mapM provider
    let loans ← b.loans.mapM fun q => (provider q.1).map fun y => (y,q.2)
    return BondLaw.barredByUS {b with directOrIndirectIncludingPartial := direct, loans := loans}
  let registered := x.books.bind BondLaw.recording
  let omissions := x.filing.bind BondLaw.omissions
  let update (a : Issue.Compliance) : Option Issue.Compliance := do
    guard ((x.books.isNone || registered.isSome) && (x.filing.isNone || omissions.isSome) &&
           (x.guarantee.isNone || backing.isSome))
    let water := x.ultimate.all (fun q => BondLaw.pooledAmount q == 0 || x.water.all BondLaw.meetsPool)
    let hedge := x.hedged.all (fun q => (BondLaw.hedgeTest q).2) && x.renew.all BondLaw.allowedRenewal
    return {a with
      registeredForm := registered.getD a.registeredForm,
      publicType := (x.books.map BondLaw.Registration.offeredType).getD a.publicType,
      maturesAfterYear := (x.books.map BondLaw.Registration.longerThanOneYearAtIssue).getD a.maturesAfterYear,
      federalGuaranteeNotExcepted := backing.getD a.federalGuaranteeNotExcepted,
      reportingMetAfterRelief := (omissions.map List.isEmpty).getD a.reportingMetAfterRelief,
      disallowedPooledOrHedge := a.disallowedPooledOrHedge || !water || !hedge}
  let investor := x.issue.bind fun s => do
    let a ← update s.process
    financeInterest {s with process := a}
  let original := x.ok.orElse fun _ => x.issue.map BondLaw.PrivateCase.process
  { ok := (original.bind update).map Issue.general149
    books := registered
    guarantee := backing
    backer := (x.backer.bind provider).map BondLaw.federalSource
    outside := x.outside.map (BondLaw.independentBasis)
    calendar := (issued.filter California.Date.valid).map BondLaw.due8038
    filing := omissions
    ultimate := x.ultimate.map (BondLaw.pooledAmount)
    water := x.water.map (BondLaw.meetsPool)
    hedged := x.hedged.map (BondLaw.hedgeTest)
    renew := x.renew.map (BondLaw.allowedRenewal)
    definitions := x.definitions.bind (BondLaw.terms)
    absence := x.absence.bind (BondLaw.lapse)
    failedYear := x.failedYear.map (BondLaw.rentalBar)
    remedied := x.remedied.map (BondLaw.cured)
    useChange := x.useChange.map (BondLaw.changedUse)
    notes := x.notes.map (BondLaw.educational)
    seniority := x.seniority.map (BondLaw.senior)
    board := x.board.bind (BondLaw.protectedDebt)
    duration := x.duration.map (BondLaw.relatedBusiness)
    brigade := x.brigade.map (BondLaw.fireException)
    privately := x.privately.map (BondLaw.consideredPrivate)
    issuerDecision := investor }

def applyInspectDebtUse (x : MunicipalInformation) := some (inspectDebtUse x)
def spaceGuarantee (n : Nat) : MunicipalInformation :=
   { calendar := some ⟨2025,7,n⟩, backer := some .rentOrChargeForSpaceportUseOnly,
     guarantee := some ⟨[.rentOrChargeForSpaceportUseOnly],[],[],10000000,false⟩,
     brigade := some ⟨⟨true,true,false⟩,[],100000,95000⟩ }

theorem spaceport_rent_after_july_four :
  (inspectDebtUse (spaceGuarantee 4)).guarantee = none ∧
  (inspectDebtUse (spaceGuarantee 5)).guarantee = some false := by decide +kernel

def requirements149Rows (x : MunicipalInformation) : TradeRows :=
  let v := inspectDebtUse x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let omission (field : BondLaw.Information) := checkIf (v.filing.any (fun fs => fs.contains field)) "Missing required information"
  let proc := x.ok.orElse fun _ => x.issue.map BondLaw.PrivateCase.process
  let status (k : BondLaw.Provider) := ok (x.backer.any (· == k))
  let hedge (pct : Nat) (annual : BondLaw.Hedge → Nat) := ok (x.hedged.any fun q => 100*annual q ≥ pct*q.spendable)
  let dates := (x.filing.map BondLaw.Notice.issued).orElse fun _ => x.calendar

  List.flatten
    [[[ok (v.books.any (fun z => z))],
      [ok (v.books.any (fun z => z))],
      [ok (x.books.any (fun z => !z.offeredType))],
      [ok (x.books.any (fun z => !z.longerThanOneYearAtIssue))],
      [ok (x.books.any (fun z => z.principalAndInterestTransferOnlyByCompliantBookEntry))],
      [ok (x.books.any (fun z => z.nominationChainResolved))],
      [ok (v.guarantee.any (fun z => z))],
      [ok (v.guarantee.any (fun z => z))],
      [ok (v.backer.any (fun z => z))],
      [ok (v.guarantee.any (fun z => z))],
      [cashProjection x.guarantee (fun z => BondLaw.pledged z)],
      [cashProjection x.guarantee (fun z => BondLaw.deposits z)],
      [ok (v.backer.any (fun z => z))],
      [ok (v.backer.any (fun z => z))],
      [status .housingAgenciesListed],
      [status .studentLoanOrEligibleMarketingAssociation],
      [status .bonnevilleAt1984Act],
      [ok (x.backer.any (fun z => match z with | .homeLoanBank .. => true | _ => false))]],
     List.replicate 6 [cashProjection x.guarantee (fun z => BondLaw.deposits z)],
     List.replicate 4 [ok (x.guarantee.any (fun z => z.applicableHousingException))],
     [[cashProjection x.guarantee (fun z => BondLaw.deposits z)],
      [ok (v.backer.any (fun z => z))],
      [ok (v.backer.any (fun z => z))],
      [ok (dates.any (fun d => d.stamp > 20250704) && x.backer == some .rentOrChargeForSpaceportUseOnly)],
      [ok (v.backer.any (fun z => z))],
      [ok (v.backer.any (fun z => z))],
      [cashProjection x.guarantee (fun z => BondLaw.deposits z)],
      [ok (v.outside.any (fun z => z.2))]],
     List.replicate 3 [ok (v.outside.any (fun z => z.1))],
     [[ok (x.outside.any (fun z => z.northwestPowerOr608a6A))],
      [ok (x.outside.any (fun z => z.housing11b))],
      [ok (x.outside.any (fun z => z.issued < 19840619))]],
     List.replicate 3 [ok ((proc.bind Issue.Compliance.daysUntilRefundedRedemption).any (· > 90))],
     [[ok (v.ok.any (fun z => z))],
      [day v.calendar],
      [omission .issuerIdentity],
      [omission .issueAndEachBondTermsNetProceedsCostsReserves],
      [omission .representativeOrReferendum]],
     List.replicate 4 [omission .initialPrincipalUsersParentsAnd144DeemedUsers],
     [[omission .propertyFinanced],
      [omission .certificationDesignatedStateOfficialOrGovernor],
      [omission .otherAsRequired],
      [ok (x.filing.any (fun z => !z.privateBond))],
      [day (x.filing.bind BondLaw.Notice.grantedExtension?)],
      [ok (v.water.any (fun z => z))],
      [ok (v.water.any (fun z => z))],
      [ok (x.water.any (fun z => BondLaw.meetsHorizon z.endYearOneFromOriginal 30))],
      [ok (x.water.any (fun z => BondLaw.meetsHorizon z.endYearThreeFromOriginal 95))]],
     List.replicate 3 [checkIf x.water.isSome "Evaluate reasonable expectations excluding rate or law changes and deduct issue costs and necessary interest"],
     List.replicate 3 [ok (x.water.any (fun z => BondLaw.counselPaid z.costs))],
     [[ok (x.water.any (fun z => 10*z.priorWrittenIdentifiedCommitments ≥ 3*z.netAtIssue))]],
     List.replicate 3 [ok (x.water.any (fun z => z.stateToSubordinateOrStateWaterFund))],
     [[cashProjection x.water (fun z => z.endYearThreeFromOriginal.loansExpectedIgnoringRateAndLawChanges)],
      [cashProjection x.water (fun z => z.endYearThreeFromOriginal.loansExpectedIgnoringRateAndLawChanges)],
      [cashProjection x.water (fun z => z.endYearThreeFromOriginal.lent)],
      [cashProjection x.water (fun z => z.endYearThreeFromOriginal.redeemedWithin90Days)]],
     List.replicate 3 [cashProjection v.ultimate (fun z => z)],
     [[ok (x.ultimate.any (fun z => z.other146CapOrButForRefunding))],
      [ok (x.ultimate.any (fun z => z.provision143l3))]],
     List.replicate 4 [cashProjection v.ultimate (fun z => z)],
     [[ok (v.hedged.any (fun z => z.2))],
      [ok (v.hedged.any (fun z => z.2))],
      [ok (x.hedged.any (fun z => BondLaw.counselPaid z.costs))],
      [ok (v.hedged.any (fun z => z.2))],
      [hedge 10 BondLaw.Hedge.expectedOne],
      [hedge 30 BondLaw.Hedge.expectedTwo],
      [hedge 60 BondLaw.Hedge.expectedThree],
      [hedge 85 BondLaw.Hedge.expectedFive],
      [ok (v.hedged.any (fun z => z.1))],
      [hedge 85 BondLaw.Hedge.expectedThree],
      [ok (x.hedged.any (fun z => 2*z.guaranteedNonPurposeFourOrMoreYears ≤ z.gross))],
      [cashProjection x.hedged (fun z => BondLaw.exceptedBalance z)],
      [cashProjection x.hedged (fun z => z.nonspecifiedExemptBonds)],
      [cashProjection x.hedged (fun z => z.nonspecifiedExemptBonds)],
      [cashProjection x.hedged (fun z => z.bonaFideDebtService)],
      [ok (x.hedged.any (fun z => z.daysPending ≤ 30))]],
     List.replicate 3 [ok (v.renew.any (fun z => z))],
     [[ok (x.renew.any (fun z => z.averageMaturityNoLater))],
      [ok (x.renew.any (fun z => z.now ≤ z.outstanding))],
      [ok (v.renew.any (fun z => z))],
      [ok (v.renew.any (fun z => z))],
      [ok (x.renew.any (fun z => 20*z.expectedThree < 17*z.originallySpendable && 20*z.expectedFive ≥ 17*z.originallySpendable))],
      [ok (x.renew.any (fun z => 20*z.spentBeforeAcrossAllOriginals ≥ 17*z.spendableAcrossAllOriginals))],
      [cashProjection x.hedged (fun z => z.spendable)],
      [ok (x.hedged.any (fun z => z.scheduleApprovedForConstructionOverFiveYears))],
      [ok (x.hedged.any (fun z => BondLaw.counselPaid z.costs))],
      [checkIf x.hedged.isSome "Verify deemed refunding and spendable amounts by regulation"]]]

def afterIssuanceRows (x : MunicipalInformation) : TradeRows :=
  let v := inspectDebtUse x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)

  List.flatten
    [[[ok v.definitions.isSome],
      [ok (v.definitions.any (fun z => z.bond))],
      [ok (v.definitions.any (fun z => z.publicUnit))],
      [cashProjection v.definitions (fun z => z.net)],
      [ok (v.definitions.any (fun z => z.charity))],
      [ok (v.definitions.any (fun z => z.publiclyOwned))],
      [ok (v.definitions.any (fun z => z.exempt))],
      [cashProjection v.absence (fun z => z)],
      [cashProjection x.absence (fun z => z.reliefGrantedForHardshipAndCircumstancesBeyondControl)],
      [ok (v.failedYear.any (fun z => z))],
      [ok (x.failedYear.any (fun z => z.purportedExemptPrivate142a7))],
      [ok (x.failedYear.any (fun z => z.failed142dOrApplicableRefundedPredecessor))],
      [ok (v.failedYear.any (fun z => z))],
      [cashProjection (v.useChange.bind Prod.snd) (fun n => n)],
      [ok (x.useChange.any (fun z => z.purportedPrivateExemptCharityAndUsedInOutsideBusiness))],
      [ok (x.useChange.any (fun z => z.stillCharitablyOwned))],
      [cashProjection (v.useChange.bind Prod.snd) (fun n => n)],
      [cashProjection v.useChange (fun z => z.1)],
      [cashProjection v.useChange (fun z => z.1)],
      [ok (x.useChange.any (fun z => z.purportedPrivateExemptFacilityNotHousingOrSmallAndNotAuthorizedUse))],
      [cashProjection v.useChange (fun z => z.1)]],
     List.replicate 3 [ok (x.useChange.any (fun z => z.purportedPrivateExemptWithRequiredOwnershipLost))],
     [[cashProjection v.useChange (fun z => z.1)],
      [ok (x.useChange.any (fun z => z.purportedSmallNoLongerQualified))],
      [ok (v.remedied.any (fun z => z))],
      [ok (v.remedied.any (fun z => z))],
      [cashProjection (x.useChange.bind BondLaw.ChangeOfUse.amountsPayableForUseInstead?) (fun n => n)],
      [cashProjection x.useChange (fun z => z.interestOnAffectedPortion)],
      [cashProjection x.useChange (fun z => z.otherCommonAreaInterestOfAffectedUser)],
      [checkIf x.useChange.isSome "Allocate costs including shared space and test remediation"]],
     List.replicate 3 [ok (v.notes.any (fun z => z))],
     [[ok (x.notes.any (fun z => z.nonprofitCorporation && z.establishedAndOperatedSolelyForHEA1965Notes))],
      [ok (x.notes.any (fun z => z.organizedAtStateOrSubdivisionRequest))],
      [ok (v.board.any (fun z => z))],
      [ok (v.board.any (fun z => z))],
      [ok (x.board.any (fun z => z.timelyTransferAllNotesAndPledgedAssets))],
      [ok (x.board.any (fun z => z.timelyProvisionForAllFundingBondDebt))],
      [ok (x.board.any (fun z => z.succeedsToEducationAgreementsAsPermitted))],
      [ok (x.board.any (fun z => z.electingIssuersImmediatelyHoldAllSenior))],
      [ok (x.board.any (fun z => z.transfereeNotTaxExempt))],
      [ok (v.board.any (fun z => z))],
      [ok (x.board.any (fun z => z.issuerTimelyExemptCharityNoLongerDescribed))],
      [ok (x.board.any (fun z => z.issuerTimelyExemptCharityNoLongerDescribed))],
      [ok (x.board.any (fun z => 5*z.compensatedDirectlyOrIndirectlyForTransfereeIncludingEquivalentOfficerExcludingOwnBoard ≤ z.boardTimelyCount))],
      [ok (v.seniority.any (fun z => z.1))],
      [ok (x.seniority.any (fun z => z.fullProRataButPriorOnLiquidation))],
      [cashProjection v.seniority (fun z => z.2)],
      [cashProjection x.seniority (fun z => z.fmvAtSettlement)],
      [cashProjection x.seniority (fun z => ((z.valueOfExchangeAssets-z.assumedLiabilities) : Nat))],
      [ok (x.seniority.any (fun z => z.redeemableAtHoldersDemandWithinTenYearsOfElection))],
      [ok (x.seniority.any (fun z => z.noSuperiorRightsThroughout))]],
     List.replicate 3 [num (x.board.map (fun z => z.compensatedDirectlyOrIndirectlyForTransfereeIncludingEquivalentOfficerExcludingOwnBoard))],
     [[ok (x.board.any (fun z => z.scholarshipOrStudentBondOutstandingAtElectionOrRefundingChain))],
      [ok (v.duration.any (fun z => z))],
      [ok (v.duration.any (fun z => z))],
      [num (x.duration.map (fun z => z.issuerYearEndContainingTenthAnniversary))],
      [ok (x.board.any (fun z => z.revokedWithConsent))]],
     List.replicate 3 [ok (v.brigade.any (fun z => z))],
     [[cashProjection x.brigade (fun z => z.firehouseIncludingRelatedSubordinateLandOrEngine)],
      [ok (v.brigade.any (fun z => z))],
      [ok (x.brigade.any (fun z => z.unit.constitutedAndOperatingToProvideFireOrEmergencyCare))],
      [ok (x.brigade.any (fun z => z.unit.obligatedByWrittenSubdivisionFireAgreementInArea))],
      [ok (x.brigade.any (fun z => z.allOtherFireProviders.isEmpty || (z.unit::z.allOtherFireProviders).all BondLaw.longstanding))],
      [ok (v.privately.any (fun z => z))]]]

def municipalReportingCalcRule (k : String) (x : MunicipalInformation) : Option (Resolution InterestConditions) := do
  guard (["US:149","US:150"].contains k)
  let r ← applyInspectDebtUse x
  return .onlyWhen true r r

theorem municipalReportingCalc_exact (k : String) (x : MunicipalInformation) (r : InterestConditions) :
    resolve (municipalReportingCalcRule k) x = some r ↔ permits (municipalReportingCalcRule k) x r :=
  prescribed_effect _ _ _

inductive MunicipalReportingQuestion where
  | requirements149 (facts : MunicipalInformation)
  | afterIssuance (facts : MunicipalInformation)
  deriving Repr, ToJson, FromJson

def municipalReportingPlan : MunicipalReportingQuestion → Plan TradeEffect
  | .requirements149 x => ⟨"US:149",requirements149Rows x⟩
  | .afterIssuance x => ⟨"US:150",afterIssuanceRows x⟩

abbrev municipalReportingRule := readPlan municipalReportingPlan
theorem municipalReporting_cases (k : String) (x : MunicipalReportingQuestion) (v : Judgments TradeEffect) :
    resolve (municipalReportingRule k) x = some v ↔ permits (municipalReportingRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
