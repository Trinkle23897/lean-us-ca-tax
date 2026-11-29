import TaxLaw.SourceReading
import TaxLaw.Options
import TaxLaw.PassThrough

namespace TaxLaw.SmallFirm
open SourceReading Lean
open California (Date)

inductive Shareholder where
  | individual (nonresidentAlien : Bool) | estate | grantor (usOwner : Bool)
  | grantorAfterDeathOrStockFromWill (on : Date)
  | voting (eligibleBeneficialOwners : Bool) | qualifiedBankIRA
  | exempt (us ca : Bool) | qsst (termsQualified incomeDistributedOrRequiredUSIndividual consent : Bool)
  | esbt (beneficiariesEligible noPurchase election noDisqualifyingUS noDisqualifyingCA : Bool)
  | ineligible
  deriving Repr, ToJson, FromJson

/-- All trusts must be domestic. A foreign trust is classified ineligible.
    Check ESBT potential current beneficiaries separately from permitted
    beneficiaries and the nonresident-alien special rule. -/
def admits (ca : Bool) (now : Date) : Shareholder → Bool
  | .individual n => !n
  | .estate | .qualifiedBankIRA => true
  | .grantor ok | .voting ok => ok
  | .grantorAfterDeathOrStockFromWill d =>
    let last := ISO.afterMonths d 24
    d.valid && last.valid && d.stamp ≤ now.stamp && now.stamp < last.stamp
  | .qsst terms paid file => terms && paid && file
  | .esbt ok noBuy elected us here => ok && noBuy && elected && (if ca then here else us)
  | .exempt us here => if ca then here else us
  | .ineligible => false

structure Owner where
  typeOf : Shareholder
  /-- Each beneficial interest has already been attributed. Same
      family ID only when grouping under (c)(1) is verified. -/
  countingGroup : Nat
  allConsent : Bool
  deriving Repr, FromJson, ToJson

def mayGroup (family : Bool) (youngestDistanceOnApplicableDate : Nat) :=
  family && youngestDistanceOnApplicableDate ≤ 6

structure Company where
  domestic : Bool
  bankReserveInsuranceOrDISC : Bool
  stockClassesExcludingVotesAndStraightDebt : Nat
  owners : List Owner
  deriving Repr, ToJson, FromJson

def count (b : Company) := (b.owners.map Owner.countingGroup).eraseDups.length
def small (ca : Bool) (date : Date) (b : Company) :=
  b.domestic && !b.bankReserveInsuranceOrDISC && b.stockClassesExcludingVotesAndStraightDebt == 1 &&
    !b.owners.isEmpty && count b ≤ 100 && b.owners.all (fun h => admits ca date h.typeOf)

def smallCompany : Article "US:1361" :=
  ⟨direct (fun x : Date × Company => x.1.valid) (fun x => small false x.1 x.2)⟩

theorem vote_class (b : Company) (h : b.stockClassesExcludingVotesAndStraightDebt ≠ 1) (d : Date) :
    small false d b = false := by simp [small,h]

def permittedYear : Article "US:1378" := ⟨direct (fun q : Date × Bool => q.1.valid)
  (fun q => (q.1.month == 12 && q.1.day == 31) || q.2)⟩

/-- Eligibility of an S parent, ownership of all stock, valid federal
    election, domestic eligible subsidiary, and CA operations or
    registration in the year are checked separately. -/
structure Subsidiary where
  ownedPercentBP : Nat
  eligibleAndParentS : Bool
  electedFederal : Bool
  incorporatedQualifiedOrActiveHere : Bool

def ignored (x : Subsidiary) :=
  x.ownedPercentBP == 10000 && x.eligibleAndParentS && x.electedFederal

def forParent (x : Subsidiary) :=
  (ignored x,if ignored x && x.incorporatedQualifiedOrActiveHere then 800 else 0)

def subsidiary : Article "CA:23800.5" := ⟨direct (fun _ => true) forParent⟩

theorem consolidated_liable (x : Subsidiary) (h : (forParent x).2 > 0) :
    ignored x = true ∧ x.ownedPercentBP = 10000 := by
  simp only [forParent] at h
  split at h <;> simp_all [ignored]

/-- Income recomputation directed by FTB does not destroy S status. -/
def combined : Article "CA:23801" := ⟨direct (fun s : Bool × Bool => s.1) (fun s => (true,s.2))⟩

def fringe (s : Nat × Nat) := s.1 > 200 || s.2 > 200
def benefits := direct (fun _ => true) fringe
def partners : Article "US:1372" := ⟨benefits⟩
def partnersHere : Article "CA:23807" := ⟨benefits⟩
structure ForeignEffects where
  subchapterNPart : Nat
  subpart : String
  section904f : Bool
  madeOrTerminatedElection : Bool

def partnershipTreatment (x : ForeignEffects) :=
  x.subchapterNPart == 5 || (x.subchapterNPart == 3 && ["A","F"].contains x.subpart)
def foreignItems : Article "US:1373" := ⟨direct (fun _ => true)
  (fun x => (partnershipTreatment x, x.section904f && x.madeOrTerminatedElection))⟩

structure OldElection where
  former1372aStillEffective : Bool
  electedLastYearBeforeEnactment : Bool
  priorIncomePeriodBegins : Nat
  oldCarryFromAnElectionYear : Nat
  electedFirstPostYear : Bool
def priorElection : Article "US:1379" := ⟨direct (fun _ => true)
  (fun x : OldElection => (x.former1372aStillEffective,
     x.electedLastYearBeforeEnactment && x.priorIncomePeriodBegins < 19830101,
     if x.electedLastYearBeforeEnactment && x.electedFirstPostYear then x.oldCarryFromAnElectionYear else 0))⟩
def exclude : Article "CA:23808" := ⟨direct (fun n : Nat => n == 1373 || n == 1379)
  (fun _ => false)⟩

theorem strictly_above_two : fringe (200,200) = false ∧ fringe (100,201) = true := by decide +kernel

end TaxLaw.SmallFirm
