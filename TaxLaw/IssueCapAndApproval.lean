import TaxLaw.MarketEntries
import TaxLaw.BorrowedMunicipals

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure VolumeAndConsent where
  estimates : Option (String) := none
  possession : Option (Nat × Nat × Nat) := none
  steps : Option (Nat × Nat) := none
  share : Option (BondLaw.IssuerPopulation) := none
  assignor : Option (BondLaw.Alternate) := none
  overlap : Option (Nat × Nat × Bool) := none
  elected : Option (BondLaw.Election) := none
  supplement : Option (Nat × Nat) := none
  period : Option (BondLaw.CarryClaim × BondLaw.CarryLot) := none
  ordering : Option (BondLaw.CarryClaim) := none
  fourths : Option (BondLaw.VolumeClass) := none
  waste : Option (FinancingLaw.GovernmentLease) := none
  allowed : Option (Issue.Volume × BondLaw.VolumeClass) := none
  principalRedemption : Option (BondLaw.Maturing) := none
  rentalRedemption : Option (BondLaw.NewRentalLoan) := none
  border : Option (BondLaw.Border) := none
  spent : Option (BondLaw.Taken) := none
  holding : Option (BondLaw.Holder) := none
  term : Option (Issue.General × Nat) := none
  pooled : Option (BondLaw.PooledTerm) := none
  hospital : Option (BondLaw.HospitalTerm) := none
  land : Option (BondLaw.AirportLand) := none
  parcel : Option (BondLaw.Parcel) := none
  farmer : Option (BondLaw.NewFarmer) := none
  inflation : Option (Nat × Nat) := none
  item : Option (BondLaw.Work × BondLaw.CapitalRehab) := none
  rehabilitated : Option (BondLaw.Work) := none
  classes : Option (List BondLaw.Use × Bool) := none
  hearing : Option (BondLaw.Vote) := none
  permission : Option (BondLaw.PublicVote) := none
  requester : Option (BondLaw.OnBehalf) := none
  tests : Option (BondLaw.SharedTests) := none
  issue : Option BondLaw.PrivateCase := none
  deriving Repr, FromJson, ToJson

structure AllocatedFinance where
  estimates : Option (Nat × Nat × Nat × Nat)
  possession : Option (Nat × Nat)
  steps : Option (Nat × Nat)
  share : Option (Nat × Nat)
  assignor : Option (Bool × Bool)
  overlap : Option (Nat × Nat)
  elected : Option (Bool)
  supplement : Option (Nat × Nat)
  period : Option (Bool)
  ordering : Option (Nat × Nat × Nat × Nat)
  fourths : Option (Nat)
  waste : Option (Bool)
  allowed : Option (Bool)
  principalRedemption : Option (Nat)
  rentalRedemption : Option (Nat)
  border : Option (Bool)
  spent : Option (Nat)
  holding : Option (Bool)
  term : Option (Bool)
  pooled : Option (Bool)
  hospital : Option (Bool)
  land : Option (Nat)
  parcel : Option (Bool)
  farmer : Option (Bool × Bool × Bool)
  inflation : Option (Nat)
  item : Option (Nat)
  rehabilitated : Option (Bool)
  classes : Option (BondLaw.Restriction)
  hearing : Option (Bool)
  permission : Option Bool
  requester : Option (List String)
  tests : Option (Bool)
  issuerDecision : Option MunicipalHolder
  deriving Repr, DecidableEq, ToJson

def testVolumeUse (x : VolumeAndConsent) : AllocatedFinance :=
  { estimates := (x.estimates.orElse fun _ => x.issue.map BondLaw.PrivateCase.state).bind BondLaw.totals2025
    possession := x.possession.bind (BondLaw.territoryFloor)
    steps := x.steps.bind (BondLaw.perCapita)
    share := x.share.bind (BondLaw.issuerShare)
    assignor := x.assignor.map (BondLaw.canOverride)
    overlap := x.overlap.bind (BondLaw.overlap)
    elected := x.elected.map (BondLaw.canElect)
    supplement := x.supplement.bind (BondLaw.additional2008)
    period := x.period.map (BondLaw.transferable)
    ordering := (x.ordering.orElse fun _ => x.issue.map BondLaw.issuerDebts).map BondLaw.consumed
    fourths := x.fourths.map (BondLaw.fourths)
    waste := x.waste.map (FinancingLaw.treatAsOwner true)
    allowed := x.allowed.map (BondLaw.consumes)
    principalRedemption := x.principalRedemption.map (BondLaw.remainingFace)
    rentalRedemption := x.rentalRedemption.map (BondLaw.treatedAsRefund)
    border := x.border.map (BondLaw.mayFinance)
    spent := x.spent.map (BondLaw.reducesCap)
    holding := x.holding.map (BondLaw.barredDuringHolding)
    term := x.term.map (BondLaw.averaged)
    pooled := x.pooled.map (BondLaw.byLoan)
    hospital := x.hospital.map (BondLaw.insurance)
    land := x.land.map (BondLaw.countedLand)
    parcel := x.parcel.map (BondLaw.barsFirst)
    farmer := x.farmer.map (BondLaw.beginningFinance)
    inflation := x.inflation.map (BondLaw.farmIncrease)
    item := x.item.map (BondLaw.rehabAmount)
    rehabilitated := x.rehabilitated.map (BondLaw.priorProperty)
    classes := x.classes.map (BondLaw.restricted)
    hearing := x.hearing.map (BondLaw.validVote)
    permission := (x.permission.orElse fun _ => x.issue.map BondLaw.PrivateCase.publicApprovals).map BondLaw.approved147
    requester := x.requester.map (BondLaw.publicSponsors)
    tests := x.tests.map (BondLaw.tests)
    issuerDecision := x.issue.bind financeInterest }

def applyTestVolumeUse (x : VolumeAndConsent) := some (testVolumeUse x)
def renewalAllocation (prior : Nat) : VolumeAndConsent :=
  { issue := some (BondLaw.renewalInvestor prior), tests := some BondLaw.landDistrict }

def issuanceLimit (principal : Nat) : VolumeAndConsent :=
   { allowed := some (⟨400000,11,1,0,principal,true⟩,⟨.exemptFacility 0,17,true⟩) }

theorem quarter_cap_has_no_truncation :
   (testVolumeUse (issuanceLimit 40)).allowed = some true ∧
   (testVolumeUse (issuanceLimit 41)).allowed = some false := by decide +kernel

def volumeLimitsRows (x : VolumeAndConsent) : TradeRows :=
  let v := testVolumeUse x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let basis := v.issuerDecision
  let charge := (x.fourths.orElse fun _ => x.allowed.map Prod.snd).orElse fun _ => x.issue.map BondLaw.volumeClass
  let volume (tag : Nat) := countIf (charge.any fun c => c.facilityNumber == tag) ((charge.map BondLaw.fourths).getD 0)
  let fraction (t : Option (Nat × Nat)) := fractionProjection t (fun z => (z.1,z.2))

  List.flatten
    [[[ok (v.allowed.getD false || basis.any MunicipalHolder.passes146)]],
     List.replicate 5 [fraction v.share],
     [[num (x.share.map (fun z => z.jurisdiction))],
      [num (x.share.map (fun z => z.whole))],
      [num (v.overlap.map Prod.fst), num (v.overlap.map Prod.snd)]],
     List.replicate 4 [cashProjection v.estimates (fun z => z.2.1)],
     List.replicate 4 [centProjection v.steps Prod.fst, cashProjection v.steps (fun z => z.2)],
     List.replicate 4 [ok (x.share.any (fun z => z.agency == .constitutionalHomeRule))],
     List.replicate 6 [fraction v.possession],
     List.replicate 7 [fraction v.supplement],
     [[ok (v.assignor.any (fun z => z.1))],
      [ok (v.assignor.any (fun z => z.1))]],
     List.replicate 4 [ok (v.assignor.any (fun z => z.2))],
     [[ok (x.assignor.any (fun z => z.cityConsentsOrProperHomeRuleLawChange))],
      [ok (v.elected.any (fun z => z))],
      [cashProjection x.elected (fun z => z.cap)],
      [cashProjection x.elected (fun z => z.used)],
      [ok (v.elected.any (fun z => z))],
      [ok (v.elected.any (fun z => z))],
      [cashProjection x.elected (fun z => ((z.forEach.map Prod.snd).sum : Nat))],
      [cashProjection x.elected (fun z => ((z.forEach.map Prod.snd).sum : Nat))],
      [ok (v.period.any (fun z => z))],
      [cashProjection v.ordering (fun z => z.1), cashProjection v.ordering (fun z => z.2.1), cashProjection v.ordering (fun z => z.2.2.1), cashProjection v.ordering (fun z => z.2.2.2)],
      [ok (x.elected.any (fun z => z.alreadyIrrevocablyElected))]],
     List.replicate 5 [ok (x.elected.any (fun z => z.forEach.all (fun e => BondLaw.authorized e.1)))],
     List.replicate 3 [ok (x.period.any (fun z => z.2.housing2008 && BondLaw.supplemental z.1))],
     [[num (charge.map BondLaw.fourths)],
      [ok (charge.any (fun z => z.category == .veteranMortgage))],
      [ok (charge.any (fun z => z.category == .charity501c3))],
      [ok (charge.any (fun z => [1,2,12,13,14,15].contains z.facilityNumber))],
      [volume 11],
      [volume 16],
      [volume 17],
      [ok (charge.any fun z => z.ownedUnder142Or146 && [11,16].contains z.facilityNumber)],
      [volume 6],
      [ok (v.waste.any (fun z => z))]],
     List.replicate 8 [cashProjection v.principalRedemption (fun z => z)],
     [[day (x.principalRedemption.map (fun z => z.firstIssued))],
      [ok (x.principalRedemption.any (fun z => z.advance))]],
     List.replicate 5 [cashProjection v.rentalRedemption (fun z => z)],
     [[num (v.estimates.map (fun z => z.1))],
      [ok (x.border.any (fun z => z.inState))]],
     List.replicate 5 [ok (v.border.any (fun z => z))],
     [[checkIf x.border.isSome "Use state of volume assigned to scholarship obligations"],
      [cashProjection x.spent (fun z => z.assigned141b5)],
      [cashProjection x.spent (fun z => ((z.advanceWouldConsume141b5-z.advanceReliefBySecretary) : Nat))],
      [cashProjection v.spent (fun z => z)],
      [cashProjection x.spent (fun z => z.forgoneForCertificates)],
      [cashProjection x.spent (fun z => z.certificateExcess25f)]]]

def issueConditionsRows (x : VolumeAndConsent) : TradeRows :=
  let v := testVolumeUse x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let basis := v.issuerDecision
  let approval := x.permission.orElse fun _ => x.issue.map BondLaw.PrivateCase.publicApprovals
  let general := x.tests.orElse fun _ => x.issue.map BondLaw.assessAll
  let clas (p : Alt.Purpose) := ok (general.any (fun z => z.classKind == p))

  List.flatten
    [[[ok (v.holding.any (fun z => z))]],
     List.replicate 5 [ok (x.holding.any (fun z => z.partnerOrSShareholderOrSpouseOrMinorChild || (BondLaw.relatedPrincipal z.commonWithSubstantialUser).1))],
     List.replicate 3 [ok (v.term.any (fun z => z))],
     List.replicate 3 [checkIf x.term.isSome "Use weighted issue prices and estimated economic lives at later placement or issue"],
     List.replicate 5 [cashProjection x.term (fun z => z.1.financedLand)],
     [[ok (v.pooled.any (fun z => z))],
      [ok (v.pooled.any (fun z => z))],
      [ok (x.pooled.any (fun z => Issue.percentAtLeast 95 z.acquisitionLoanUse z.net))],
      [ok (x.pooled.any (fun z => z.loans.all BondLaw.averaged))],
      [cashProjection x.pooled (fun z => z.preIssueDemandSurvey)],
      [ok (x.pooled.any (fun z => z.allExcessRedeemedAsapWithin18Months))],
      [num (x.pooled.map (fun z => z.latestMonthsAfterOriginal))],
      [ok (v.hospital.any (fun z => z))],
      [ok (general.any fun z => 4*z.assessed.countedAcquisitionLand ≥ z.net)],
      [ok (general.any fun z => 4*z.assessed.countedAcquisitionLand ≥ z.net)],
      [ok (general.any fun z => z.assessed.nonexceptedFarmland)],
      [ok (v.farmer.any (fun z => z.1))],
      [ok (v.farmer.any (fun z => z.1))],
      [ok (x.farmer.any (fun z => z.usedOnFarm6420))],
      [ok (x.farmer.any (fun z => z.individualAcquirerPrincipalUserParticipatingMateriallyAndSubstantially))],
      [ok (v.farmer.any (fun z => z.1))],
      [ok (v.farmer.any (fun z => z.1))],
      [ok (x.farmer.any (fun z => z.historyIncludingSpouseAndMinorChildren.any BondLaw.barsFirst))],
      [ok (x.farmer.any (fun z => z.priorFamilyFinancing+z.proposedFinancing ≤ 667500))],
      [ok (v.parcel.any (fun z => z))],
      [ok (x.parcel.any (fun z => z.disposedInInsolvencyWithDebt108))],
      [ok (v.farmer.any (fun z => z.1))],
      [ok (v.farmer.any (fun z => z.1))]],
     List.replicate 5 [ok (v.farmer.any (fun z => z.2.1))],
     [[ok (v.farmer.any (fun z => z.2.2))],
      [ok (x.farmer.any (fun z => z.atFairMarketValue))],
      [ok (x.farmer.any (fun z => !z.relatedSellerRetainsFinancialInterest))]],
     List.replicate 4 [cashProjection v.inflation (fun z => z), val x.farmer.isSome 667500],
     List.replicate 3 [cashProjection v.land (fun z => z)],
     List.replicate 4 [ok (v.rehabilitated.any (fun z => z))],
     [[ok (x.rehabilitated.any (fun z => z.otherStructure))]],
     List.replicate 6 [cashProjection v.item (fun z => z)],
     [[ok (v.rehabilitated.any (fun z => z))],
      [ok (v.classes.any (fun z => z.bars147))]],
     List.replicate 6 [ok (v.permission.any (fun z => z))],
     [[ok (v.hearing.any (fun z => z))],
      [ok (x.hearing.any (fun z => z.representativeApprovedFollowingPublicHearing && z.hearingFollowedReasonablePublicNotice))],
      [ok (x.hearing.any (fun z => z.votersApprovedInReferendum))],
      [ok (approval.any BondLaw.PublicVote.issuedUnderPlanWithRequisiteApprovals)],
      [ok (approval.any BondLaw.PublicVote.issuedUnderPlanWithRequisiteApprovals)],
      [ok (approval.any BondLaw.PublicVote.allOrSubstantiallyAllFinanceFacilityOrRefundUnderPlan)],
      [ok (approval.any fun z => z.refundsApprovedBond && !z.advancesRefund && z.averageMaturityNoLater)]],
     List.replicate 8 [ok (v.hearing.any (fun z => z))],
     List.replicate 4 [ok (approval.any BondLaw.PublicVote.ownerOperatorAirportOrHighSpeedRailIssuer)],
     [[num (v.requester.map (fun z => z.length))],
      [num (v.requester.map (fun z => z.length))],
      [cashProjection general (fun z => z.assessed.costsFinanced), ok (basis.any MunicipalHolder.passes147)],
      [ok (general.any fun z => z.proceeds ≤ 20000000 && (z.classKind == .mortgage || z.classKind == .veteranMortgage))],
      [clas .mortgage, clas .veteranMortgage, clas .studentLoan],
      [clas .charity501c3],
      [ok (general.any fun z => z.number142 == 13)]]]

def capAndApprovalCalcRule (k : String) (x : VolumeAndConsent) : Option (Resolution AllocatedFinance) := do
  guard (["US:146","US:147"].contains k)
  let r ← applyTestVolumeUse x
  return .onlyWhen true r r

theorem capAndApprovalCalc_exact (k : String) (x : VolumeAndConsent) (r : AllocatedFinance) :
    resolve (capAndApprovalCalcRule k) x = some r ↔ permits (capAndApprovalCalcRule k) x r :=
  prescribed_effect _ _ _

inductive CapAndApprovalQuestion where
  | volumeLimits (facts : VolumeAndConsent)
  | issueConditions (facts : VolumeAndConsent)
  deriving Repr, ToJson, FromJson

def capAndApprovalPlan : CapAndApprovalQuestion → Plan TradeEffect
  | .volumeLimits x => ⟨"US:146",volumeLimitsRows x⟩
  | .issueConditions x => ⟨"US:147",issueConditionsRows x⟩

abbrev capAndApprovalRule := readPlan capAndApprovalPlan
theorem capAndApproval_cases (k : String) (x : CapAndApprovalQuestion) (v : Judgments TradeEffect) :
    resolve (capAndApprovalRule k) x = some v ↔ permits (capAndApprovalRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
