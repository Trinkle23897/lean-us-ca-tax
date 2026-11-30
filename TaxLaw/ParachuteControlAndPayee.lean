import TaxLaw.CompanyBusinessTests
import TaxLaw.Affiliated
import TaxLaw.SmallCorporation
import TaxLaw.Severance

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)
open Elections (Holding)

-- Reg. §1.280G-1, Q/A-27 through 29. One buyer or persons
-- acting as a group. Holdings include the prescribed §318
-- attribution and vested-option adjustments.
def validChangeHolding (s : Holding) := s.votes.valid && s.value.valid
def halfOwned280G (s : Holding) :=
  2*s.votes.owned ≥ s.votes.total || 2*s.value.owned ≥ s.value.total
def majorityOwned280G (s : Holding) := s.votes.majority || s.value.majority
inductive AssetRecipient where
  | unconnected
  | previousOwnerForStock
  | entityOwnedByTransferor (after : Holding)
  | ownerOfTransferor (after : Holding)
  | entityOwnedBySameOwner (transferor entity : Holding)
  deriving Repr, FromJson, ToJson
def recipientHoldings : AssetRecipient → List Holding
  | .entityOwnedByTransferor h | .ownerOfTransferor h => [h]
  | .entityOwnedBySameOwner a b => [a,b]
  | _ => []
def exemptAssetRecipient : AssetRecipient → Bool
  | .unconnected => false
  | r => (recipientHoldings r).all halfOwned280G
inductive Acquisition280G where
  | noPurchase
  | stockRemaining (before after : Holding) (acquiredVotesIn12Months : Markets.Fraction)
  | assets (grossAcquiredIn12Months grossImmediatelyBefore : Nat) (recipient : AssetRecipient)
  deriving Repr, FromJson, ToJson
structure Change280G where
  day : Date
  transaction : Acquisition280G
  replacedWithoutBoardEndorsementIn12Months : Nat := 0
  directors : Nat := 1
  previouslyEffectiveControlBySameGroup : Bool := false
  otherPartyChangesOwnershipOrAssets : Bool := false
  provenTransferOfEffectiveControl : Option Bool := none
  deriving Repr, FromJson, ToJson
def validChange280G (c : Change280G) : Bool :=
  c.day.valid && c.day.year == 2025 && c.directors > 0 &&
  c.replacedWithoutBoardEndorsementIn12Months ≤ c.directors &&
  match c.transaction with
  | .noPurchase => true
  | .stockRemaining a b v => validChangeHolding a && validChangeHolding b && v.valid
  | .assets _ before r => before > 0 && (recipientHoldings r).all validChangeHolding
def ownershipEvent280G (c : Change280G) : Bool :=
  match c.transaction with
  | .stockRemaining a b _ => !c.previouslyEffectiveControlBySameGroup && !majorityOwned280G a && majorityOwned280G b
  | _ => false
def assetsEvent280G (c : Change280G) : Bool :=
  match c.transaction with
  | .assets acquired before r => before > 0 && 3*acquired ≥ before && !exemptAssetRecipient r
  | _ => false
def presumptiveControl280G (c : Change280G) :=
  2*c.replacedWithoutBoardEndorsementIn12Months > c.directors ||
    match c.transaction with
    | .stockRemaining _ _ v => decide (5*v.owned ≥ v.total)
    | _ => false
def controlEvent280G (c : Change280G) :=
  let majorityBefore := match c.transaction with
    | .stockRemaining b .. => majorityOwned280G b
    | _ => false
  !majorityBefore && !c.previouslyEffectiveControlBySameGroup && !c.otherPartyChangesOwnershipOrAssets &&
    !ownershipEvent280G c && !assetsEvent280G c &&
    c.provenTransferOfEffectiveControl.getD (presumptiveControl280G c)
def realizedChange (c : Change280G) := ownershipEvent280G c || assetsEvent280G c || controlEvent280G c

inductive ParachutePayee where
  | employee | independent | director | personalServiceEntity | outside
  deriving DecidableEq, Repr, FromJson, ToJson
structure AuthorityPeriod where
  officerTitle : Bool
  actualAuthority : Option Bool
  rankByCompensation : Nat
  peakEmployeesOfMember : Nat
  deriving Repr, FromJson, ToJson
def officerCap (peak : Nat) := min 50 (max 3 ((peak+9)/10))
def eligibleOfficer (x : AuthorityPeriod) :=
  x.actualAuthority.getD x.officerTitle && x.rankByCompensation > 0 &&
    x.rankByCompensation ≤ officerCap x.peakEmployeesOfMember
structure PayeeStatus where
  capacity : ParachutePayee
  -- All relevant concurrent positions in the 12 months
  -- ending on the event. Headcounts omit employees normally
  -- working under 17.5 hours a week or at most six months a year.
  sharesByValueIncluding318 : Markets.Fraction
  offices : List AuthorityPeriod := []
  peakEmployeesOfGroup : Nat := 0
  payRank : Nat := 0
  annualizedQ21Compensation : Nat := 0
  ordinaryTransactionServicesForManyUnrelatedClients : Bool := false
  deriving Repr, FromJson, ToJson
def shareholder280G (p : PayeeStatus) : Bool :=
  100*p.sharesByValueIncluding318.owned > p.sharesByValueIncluding318.total
def highlyPaidCap (n : Nat) := min 250 ((n+99)/100)
def highlyPaid280G (p : PayeeStatus) :=
  p.payRank > 0 && p.payRank ≤ highlyPaidCap p.peakEmployeesOfGroup &&
  p.annualizedQ21Compensation ≥ 160000 &&
  (p.capacity == .employee || !p.ordinaryTransactionServicesForManyUnrelatedClients)
def disqualified280G (p : PayeeStatus) :=
  p.capacity != .outside && (shareholder280G p || p.offices.any eligibleOfficer || highlyPaid280G p)

def controlledHolding (n : Nat) : Holding := ⟨⟨n,100⟩,⟨n,100⟩⟩
def saleToOutside (n : Nat) : Change280G :=
  {day := ⟨2025,6,30⟩,transaction := .stockRemaining (controlledHolding 0) (controlledHolding n) ⟨n,100⟩}
theorem transfers_and_rebuttal :
    realizedChange (saleToOutside 19) = false ∧ realizedChange (saleToOutside 20) = true ∧
    realizedChange {saleToOutside 50 with provenTransferOfEffectiveControl := some false} = false ∧
    realizedChange {saleToOutside 51 with provenTransferOfEffectiveControl := some false} = true ∧
    realizedChange {saleToOutside 51 with previouslyEffectiveControlBySameGroup := true} = false :=
  by decide +kernel
theorem one_third_gross_assets :
    let moved := fun n owner => assetsEvent280G
      {saleToOutside 0 with transaction := .assets n 300 (.ownerOfTransferor (controlledHolding owner))}
    moved 99 0 = false ∧ moved 100 49 = true ∧ moved 100 50 = false := by decide +kernel
def employeeStatus (n : Nat) : PayeeStatus :=
  {capacity := .employee,sharesByValueIncluding318 := ⟨n,10000⟩,peakEmployeesOfGroup := 201,payRank := 3}
theorem three_paths_to_parachute_status :
    disqualified280G {(employeeStatus 100) with annualizedQ21Compensation := 159999} = false ∧
    disqualified280G {(employeeStatus 100) with annualizedQ21Compensation := 160000} = true ∧
    disqualified280G (employeeStatus 101) = true ∧
    eligibleOfficer ⟨false,some true,4,31⟩ = true ∧ eligibleOfficer ⟨true,none,4,30⟩ = false :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
