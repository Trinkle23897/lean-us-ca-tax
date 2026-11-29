import TaxLaw.SourceReading
import TaxLaw.Transfers
import TaxLaw.Home

namespace TaxLaw.Title
open California Lean SourceReading

-- Units are whole months, including all enforceable options.
-- The duration of a particular event means original term on
-- termination, new term on creation, and remaining term on sale.
structure Lease where
  monthsIncludingOptions : Nat
  leasedLandForExemptHomeFrom1979ExceptPart13And229 : Bool
  lessorTransfer : Bool

def long (p : Lease) := p.leasedLandForExemptHomeFrom1979ExceptPart13And229 || p.monthsIncludingOptions ≥ 420
def leaseChange (p : Lease) := long p != p.lessorTransfer

abbrev exceedsHalf (sub lease : Nat) := 2*sub > lease

inductive Transaction where
  | mineral | newTaxablePossessionExemptRealty | optionOnly
  | renewOrExtend (duringAnticipated : Bool)
  | assign (allRights : Bool)
  | lease (p : Lease)
  | subleaseExemptRealty (wholePossessoryTransfer : Bool) (sub lease : Nat)
  | joint | inCommon | lifeOrSimilarEnds | trustIrrevocable (vestOutsideTrustorAndSpouse : Bool)
  | cooperative (stockConveysExclusivePossession : Bool) | entityAndPerson | other

inductive Extent where
  | excluded | unlisted | mineralOnly | changedInterestOnly | atEndUsingNewReasonablyAnticipatedTerm
  deriving DecidableEq, Repr, ToJson

def listed (x : Transaction) : Extent :=
  let includeIf := fun b : Bool => if b then Extent.changedInterestOnly else Extent.unlisted
  match x with
  | .mineral => .mineralOnly
  | .optionOnly => .unlisted
  | .renewOrExtend true => .atEndUsingNewReasonablyAnticipatedTerm
  | .assign allRights | .trustIrrevocable allRights | .cooperative allRights => includeIf allRights
  | .lease p => includeIf (leaseChange p)
  | .subleaseExemptRealty whole sub lease => includeIf (decide (exceedsHalf sub lease) != whole)
  | .other => .unlisted
  | _ => .changedInterestOnly

def inclusions : Article "CA:61" :=
  ⟨checked (fun (_ : Transaction × Bool) => true) Prod.snd (fun x => listed x.1)
    (fun _ => Extent.excluded) (fun x => if x.2 then .excluded else listed x.1) (fun _ _ => rfl)⟩

theorem different_lease_sides (p : Lease) :
    leaseChange {p with lessorTransfer := false} = !leaseChange {p with lessorTransfer := true} := by
  unfold leaseChange long
  cases p; simp

theorem lease_edges :
    leaseChange ⟨420,false,true⟩ = false ∧ leaseChange ⟨419,false,true⟩ = true ∧
    listed (.subleaseExemptRealty true 25 50) = .changedInterestOnly ∧
    listed (.subleaseExemptRealty false 25 50) = .unlisted := by decide +kernel

-- The list of spousal transactions is non-exhaustive. The facts
-- in each constructor include the required relationship at transfer.
inductive Spousal where
  | trusteeForSpouseOrSurvivorOrBackToSpouse | spouseDeath
  | dissolutionOrSeparationDecreeOrSettlementIncludingFormer
  | coownershipSolelyBetween | entityDistributionInExchangeOnDissolution
  | anotherInterspousalTransfer | outside
  deriving DecidableEq

def eligiblePair (t : Spousal) := t != .outside
def spouses : Article "CA:63" := ⟨direct eligiblePair (fun _ => Extent.excluded)⟩

structure Partnership where
  day : Nat
  stateRegistered297 : Bool
  localRegisteredSameSexAtRegistrationNeitherWithOtherAtTransfer : Bool
  transaction : Spousal
  reassessedErroneously : Bool
  claimFiled : Option Nat
  verifiedFormProofAtTransferAndAllDetails : Bool

def partners (p : Partnership) :=
  p.day ≥ 20000101 && eligiblePair p.transaction &&
  (p.stateRegistered297 || (p.day ≤ 20150626 && p.localRegisteredSameSexAtRegistrationNeitherWithOtherAtTransfer))

def reversal (p : Partnership) :=
  partners p && p.reassessedErroneously && p.verifiedFormProofAtTransferAndAllDetails &&
    p.claimFiled.any (fun date => date ≥ p.day &&
      ((p.stateRegistered297 && p.day ≤ 20060101 && date ≤ 20090630) ||
       (p.localRegisteredSameSexAtRegistrationNeitherWithOtherAtTransfer && p.day ≤ 20150626 && date ≤ 20220630)))

structure ClosedFamily where
  dateCreated : Nat
  parentToChildStockOnDeath : Bool
  onlyParentsAndTheirChildrenEverOwned : Bool
  parentalPrincipalHomeAndChildContinuousSinceCreation : Bool
  adjustedValueBeforeFinalParentDeath : Nat

def homeCorporation (p : ClosedFamily) :=
  p.dateCreated ≥ 19750301 && p.dateCreated ≤ 19861106 &&
    p.parentToChildStockOnDeath && p.onlyParentsAndTheirChildrenEverOwned &&
    p.parentalPrincipalHomeAndChildContinuousSinceCreation && p.adjustedValueBeforeFinalParentDeath ≤ 1000000

inductive Finance where
  | oneMortgageInsured213or221d3d4or236 | housing514to516or202 | stateHousingFinanceDirect | other
  deriving DecidableEq

inductive NoChange where
  | coownersTitleOnly (sameShares : Bool)
  | toOrFromEntityTitleOnly (unchangedEachParcel also64b : Bool)
  | perfectTitle | securityOrTrusteeReplacement
  | trustIntoBySettlorSpousePartnerOrBack (presentBeneficiary revocable : Bool)
  | trustCreatedOrEndedReversionRetained (otherMonths : Nat)
  | termOrLifeReserved (termination alsoTrustOrSpouse : Bool)
  | jointTransfer (grantorStays : Bool)
  | lessor (x : Lease)
  | financialInstitutionCollectiveUnits
  | cooperative (funding : Finance) (approvedAgreements toCoopOrLimitedIncome laterIneligible : Bool)
  | historicalCoowners (day : Nat) (homeExemptWhileShared : Bool)
  | sameDenominationSpecifiedCorporations
  | correctedDeedOriginalPartiesAndRelation
  | deathCourtOrderForMinorChildrenOrSiblingsPrincipalHomeMaintained
  | inheritedChildOrWardHome (yearsDisabled12304d yearsResidence : Nat) (stillLivesThere : Bool) (groupAGI : Int)
  | subjectToSublease (subLeaseMonths originalLeaseMonths : Nat)
  | rdp (p : Partnership)
  | parentCompany (p : ClosedFamily)

def statutoryExclusion : NoChange → Bool
  | .coownersTitleOnly same | .jointTransfer same => same
  | .toOrFromEntityTitleOnly same other => same && !other
  | .trustIntoBySettlorSpousePartnerOrBack beneficiary revocable => beneficiary || revocable
  | .trustCreatedOrEndedReversionRetained n => n ≤ 144
  | .termOrLifeReserved ends other => !ends || other
  | .lessor p => p.lessorTransfer && long p
  | .cooperative funds ok low later => funds != .other && ok && low && !later
  | .historicalCoowners t home => t ≥ 19750301 && t ≤ 19810301 && home
  | .inheritedChildOrWardHome a b c agi => a ≥ 5 && b ≥ 5 && c && agi ≤ 20000
  | .subjectToSublease a b => decide (exceedsHalf a b)
  | .rdp p => partners p
  | .parentCompany p => homeCorporation p
  | _ => true

def instructions : NoChange → List String
  | .rdp p =>
    ["BOE consult assessors and prescribe reversal claim. Include description, parties, date, partnership assertion, verification and dated proof. Fee capped at actual cost. Construe liberally.",
     if reversal p then "Reverse from filing year's lien date, without earlier refund. Adjust inflation and new construction."
     else "No historical reversal determined."]
  | .parentCompany _ => ["Qualified parcel only. Report quarterly claims and amounts to BOE."]
  | .historicalCoowners .. => ["Apply to county assessor by 1982-03-26. Reverse from 1980-81 only."]
  | .inheritedChildOrWardHome .. => ["For 1984-85 apply within 30 days of later §75.31 notice or fiscal year end."]
  | .cooperative _ _ _ true | .termOrLifeReserved true false => ["Change in ownership subject to other applicable provisions."]
  | _ => []

def exceptions : Article "CA:62" :=
  ⟨direct (fun _ => true) (fun x => (statutoryExclusion x,instructions x))⟩

theorem affiliation_first (same : Bool) : statutoryExclusion (.toOrFromEntityTitleOnly same true) = false := by
  simp [statutoryExclusion]

def redeem : Article "CA:62.11" :=
  ⟨direct (fun x : Bool × Bool => x.1 && x.2) (fun _ => "§729.040(a) certificate recording excluded during redemption")⟩

structure Cotenancy where
  day : Date
  onlyTwoIndividualsTogetherOwnWholeJointOrInCommon : Bool
  deathByWillTrustIntestacyOrLawSurvivorTakesEntire : Bool
  yearJointRecordAndContinuousCoresidence : Bool
  bothPrincipalHomeownerOrDisabledVeteranResidence : Bool
  signedPerjuryAffidavitCoresidence : Bool
  separateExclusionApplies : Bool

def deathExclusion (t : Cotenancy) :=
  t.day.stamp ≥ 20130101 && t.onlyTwoIndividualsTogetherOwnWholeJointOrInCommon &&
    t.deathByWillTrustIntestacyOrLawSurvivorTakesEntire && t.yearJointRecordAndContinuousCoresidence &&
    t.bothPrincipalHomeownerOrDisabledVeteranResidence && t.signedPerjuryAffidavitCoresidence &&
    !t.separateExclusionApplies

def twoOwners : Article "CA:62.3" := ⟨direct deathExclusion (fun _ => Extent.excluded)⟩

theorem not_automatic (p : Cotenancy) :
    deathExclusion {p with signedPerjuryAffidavitCoresidence := false} = false ∧
    deathExclusion {p with separateExclusionApplies := true} = false := by simp [deathExclusion]

inductive JointEvent where
  | createOrTransfer (creation transferorsStay : Bool)
  | terminateOriginalInB (anyVestsRemainingOriginal lastOriginal : Bool)
  | terminateOtherInB (allToOriginalOrAllRemainingWithOriginal : Bool)
  | terminateOtherwise
  | presumptive (createdStamp : Nat) (jointTenantOn19750301 rebutted : Bool)

inductive JointResult where
  | none | originalsAndSpouses | transferredOnly | entireOriginalPortion | allPreviouslyExcludedPlusTransfer
  | rebuttable (applies presumed : Bool)
  deriving DecidableEq

def jointEffect : JointEvent → JointResult
  | .createOrTransfer creation yes => if !yes then .transferredOnly else
       if creation then .originalsAndSpouses else .none
  | .terminateOriginalInB goes last =>
       if last then .allPreviouslyExcludedPlusTransfer else if goes then .none else .entireOriginalPortion
  | .terminateOtherInB yes => if yes then .none else .transferredOnly
  | .terminateOtherwise => .transferredOnly
  | .presumptive day held rebutted =>
       let prior := day ≤ 19750301 && held
       .rebuttable prior (prior && !rebutted)

def jointOwners : Article "CA:65" :=
  ⟨checked (fun (_ : JointEvent × Bool) => true) Prod.snd (fun x => jointEffect x.1)
    (fun _ => JointResult.none) (fun x => if x.2 then .none else jointEffect x.1) (fun _ _ => rfl)⟩

-- Cumulate by assessment year at a fixed fair market value.
def trivialPart (totalValue : Nat) (transferredValues : List Nat) :=
  transferredValues.sum < 10000 && 20*transferredValues.sum < totalValue

structure Portion where
  joint62f : Bool
  portionChanged : Bool
  wholeValue : Nat
  sameAssessmentYearValues : List Nat
  complexUnitWithAppurtenances : Bool

def partialReset (q : Portion) :=
  !q.joint62f && q.portionChanged && !trivialPart q.wholeValue q.sameAssessmentYearValues

def fraction : Article "CA:65.1" :=
  ⟨direct partialReset (fun q => if q.complexUnitWithAppurtenances then
    "Unit plus its reserved common interests. Apply tax increase to its occupant alone."
    else "Reappraise only the changed portion.")⟩

theorem dual_test : trivialPart 200000 [5000,4999] = true ∧
    trivialPart 300000 [5000,5000] = false ∧ trivialPart 100000 [2000,3000] = false := by decide +kernel

inductive PlanAction where
  | participantOrBeneficiaryInterest | contributedRealty | acquireEmployerControlVotingBps (previous after : Nat)

def erisa (x : PlanAction) := match x with
  | .acquireEmployerControlVotingBps before after => before ≤ 5000 && after > 5000
  | _ => true

def benefitPlan : Article "CA:66" := ⟨direct erisa (fun _ => "Excluded using ERISA definitions")⟩
def purchase : Article "CA:67" :=
  ⟨direct (fun _ => true) (fun p : Bool × Bool => p.1 && p.2)⟩

-- §68. Use exact fifths of dollars for 120%. Dates of the
-- proceedings, acquisition, or final inverse-condemnation
-- judgment are supplied according to the particular branch.
structure Displacement where
  coveredDisplacementInCA : Bool
  triggeringEvent : Date
  assessment : Date
  comparable : Bool
  newAcquisition : Date
  requestDate : Date
  fourYearStart : Date
  adjustedOld : Nat
  received : Nat
  newMarket : Nat
  newCash : Nat

def substituted (p : Displacement) :=
  min (5*p.newMarket) (5*p.adjustedOld+(5*p.newCash-6*p.received))

def replacement : Article "CA:68" :=
  ⟨direct (fun p : Displacement => p.coveredDisplacementInCA && p.comparable &&
      p.triggeringEvent.stamp > 19750301 && p.assessment.stamp > 19820608)
    (fun p => (substituted p, {ISO.afterMonths p.newAcquisition 1 with day := 1},
      if p.requestDate.stamp > (ISO.afterMonths p.fourYearStart 48).stamp then
        "Last four fiscal lien dates, correct/refund/cancel with inflation and construction"
      else "Ordinary retroactive relief",
      "Not a base reset. Treat as change for supplemental roll under §68 instead of §75.10."))⟩

theorem displaced_limit (p : Displacement) (h : 5*p.newCash ≤ 6*p.received) :
    substituted p = 5*min p.newMarket p.adjustedOld := by unfold substituted; omega

end TaxLaw.Title
