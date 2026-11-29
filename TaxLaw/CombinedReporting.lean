import TaxLaw.ApportionMethod
import TaxLaw.PartEntities

namespace TaxLaw.Multistate
open Lean SourceReading
open California.Enterprise (Factor)

structure Division where
  insideOutsideSource : Bool
  properlyDividedIncomeBeforeRemovingOffshoreTransport : Int
  offshoreSeaOrAir : Int
  boardReapportioned : Bool
  writtenRequest : Bool

def division : Article "CA:25101" :=
  ⟨direct Division.insideOutsideSource (fun s =>
    (s.properlyDividedIncomeBeforeRemovingOffshoreTransport-s.offshoreSeaOrAir,
     s.boardReapportioned && s.writtenRequest))⟩

def offshoreAmendment : Article "CA:25101.1" :=
  ⟨direct (fun _ : Nat => true) (fun y => if y ≥ 1957 then "Apply transport amendment"
                                    else "Prior law, no inference")⟩

def domesticOnly : Article "CA:25101.15" :=
  ⟨Conform.includes (fun x : Nat × Bool × Bool => x.1 ≥ 2 && x.2.1 && x.2.2)
    "May use §25101 if only CA incomes and otherwise required to combine"⟩

def aircraft (time stops : Factor) : Factor :=
  ⟨3*time.here*stops.total+stops.here*time.total,4*time.total*stops.total⟩

structure Flight where
  coveredAircraft : Bool
  annualOrApprovedRepresentative : Bool
  timeAirAndGround : Factor
  arrivalsDepartures : Factor
  value25130 : Nat

def air : Article "CA:25101.3" :=
  ⟨direct (fun p : Flight => p.coveredAircraft && p.annualOrApprovedRepresentative &&
        validShare p.timeAirAndGround && validShare p.arrivalsDepartures)
    (fun p => California.Enterprise.singleSales p.value25130 (aircraft p.timeAirAndGround p.arrivalsDepartures))⟩

structure Parties where
  entities : Nat
  commonInterestsControl : Bool
  corporateControlEitherDirection : Bool
  benefitsInsiderBelowFair : Bool
  necessaryToReflectOrPreventEvasion : Bool
  otherwiseCombined : Bool

def mayCombine (p : Parties) := p.entities ≥ 2 && p.commonInterestsControl && p.necessaryToReflectOrPreventEvasion

def relatedControl : Article "CA:25102" :=
  ⟨Conform.includes mayCombine "FTB may permit or require combination, or reallocate income or deductions"⟩
def underpricing : Article "CA:25103" :=
  ⟨Conform.includes (fun p : Parties => p.benefitsInsiderBelowFair && p.necessaryToReflectOrPreventEvasion)
    "FTB may require facts and determine CA tax taking account of fair profits"⟩
def commonCorporations : Article "CA:25104" :=
  ⟨direct (fun p : Parties => p.entities ≥ 2 && p.corporateControlEitherDirection)
    (fun p => ("FTB may require consolidated report",p.necessaryToReflectOrPreventEvasion))⟩

/-- §25105(f). Compare directors electable, not the dollars of
    stock owned. Certify distinct seats even with multiple classes. -/
def majority (electable boardSize : Nat) :=
  electable ≤ boardSize && 2*electable > boardSize
def retainedVotes (stockRetained upToYear revocableProxyOrDevice : Bool) :=
  stockRetained && (upToYear || revocableProxyOrDevice)

def familyAttribution (spouse ownOrSpouseChild : Bool) (age : Nat) :=
  spouse || (ownOrSpouseChild && age < 21)
def partnershipAttribution (limited connectedGP : Bool) (capitalFraction : Factor) :=
  if limited && !connectedGP then indicator false else capitalFraction

structure Common where
  firstYear : Nat
  corporations : Nat
  directMajorityAndConnectedChainMajorities : Bool
  samePersonMajorityEach : Bool
  majorityStapledEach : Bool
  familyMajorityEachWithoutFamilyAttribution : Bool
  provedDifferentControlAndRequestedExclusion : Bool
  unitaryRequirementsMet : Bool
  multipleAvailable : Bool
  electedThisGroup : Bool

def oneGroup (p : Common) :=
  p.corporations > 1 && (p.directMajorityAndConnectedChainMajorities || p.samePersonMajorityEach ||
    p.majorityStapledEach ||
    (p.familyMajorityEachWithoutFamilyAttribution && !p.provedDifferentControlAndRequestedExclusion))
def includedGroup (p : Common) :=
  p.unitaryRequirementsMet && oneGroup p && (!p.multipleAvailable || p.electedThisGroup)

def controlledGroup : Article "CA:25105" :=
  ⟨direct (fun p : Common => p.firstYear ≥ 1995) includedGroup⟩

def membershipSurvives (restoredImmediatelyAfterDisposition restoredWithinTwoYears ftbTreatsAsContinuing : Bool) :=
  restoredImmediatelyAfterDisposition || (restoredWithinTwoYears && ftbTreatsAsContinuing)

theorem control_necessary (p : Common) (included : includedGroup p = true) :
    oneGroup p = true ∧ (p.multipleAvailable = true → p.electedThisGroup = true) := by
  simp only [includedGroup,Bool.and_eq_true,Bool.or_eq_true] at included; grind

structure Dividend where
  unitaryReportingNowOrHistorically : Bool
  toLaterFormed : Bool
  continuousMembershipSinceFormation : Bool
  ftbEvasionDenial : Bool
  dividend : Nat
  paidFromDescribedEarningsIncludingHypothetical : Nat

def eliminate (x : Dividend) :=
  if x.unitaryReportingNowOrHistorically &&
      (!x.toLaterFormed || (x.continuousMembershipSinceFormation && !x.ftbEvasionDenial)) then
    min x.dividend x.paidFromDescribedEarningsIncludingHypothetical else 0

def interCompany : Article "CA:25106" :=
  ⟨direct (fun _ => true) (fun x =>
    (eliminate x,x.dividend-eliminate x,"Keep separate for §24345 only"))⟩

theorem dividend_once (x : Dividend) :
    eliminate x + (x.dividend-eliminate x) = x.dividend ∧
    (x.toLaterFormed = true → x.ftbEvasionDenial = true → eliminate x = 0) := by
  refine ⟨?_, ?_⟩
  · unfold eliminate; split <;> omega
  · intro a b; simp [eliminate,a,b]

def combinedAuthority : Article "CA:25106.5" :=
  ⟨direct (fun required : Bool × Bool × Bool => required.1)
    (fun changesMembersOrRevivesExcludedItems => !(changesMembersOrRevivesExcludedItems.2.1 ||
      changesMembersOrRevivesExcludedItems.2.2))⟩
def foreignFacility : Article "CA:25107" :=
  ⟨direct (fun x : Conform.Institution × Bool × Bool => Conform.coveredInstitution x.1 && x.2.1)
    (fun x => ("Facility treated as outside CA",x.2.2))⟩

end TaxLaw.Multistate
