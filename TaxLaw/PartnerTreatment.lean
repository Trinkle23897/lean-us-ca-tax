import TaxLaw.Unincorporated
import TaxLaw.BusinessDeduction
import TaxLaw.DistributionReturn

namespace TaxLaw.FirmPartner
open SourceReading Lean

inductive Purpose where | passiveInvestment | productionNoSale | temporaryDealerGroup | other
  deriving DecidableEq
structure Venture where
  unincorporatedAndNotOtherEntity : Bool
  atLeastTwoOwners : Bool
  purpose : Purpose
  allElectAndSecretaryApproves : Bool
  incomeSeparable : Bool
  activeTrade : Bool
  twoSpousesOnlyAndEligibleForm : Bool
  jointReturnBothIndependentlyParticipateAndElect : Bool

inductive Treatment where
  | differentEntity | partnership | permittedExclusionWithinAuthorizedScope | divideAsSoleProprietors
  deriving DecidableEq

def classified (x : Venture) : Treatment :=
  if !x.unincorporatedAndNotOtherEntity || !x.atLeastTwoOwners then .differentEntity
  else if x.activeTrade && x.twoSpousesOnlyAndEligibleForm && x.jointReturnBothIndependentlyParticipateAndElect
    then .divideAsSoleProprietors
  else if x.purpose != .other && (x.purpose != .passiveInvestment || !x.activeTrade) &&
    x.allElectAndSecretaryApproves && x.incomeSeparable then .permittedExclusionWithinAuthorizedScope
  else .partnership

def definition : Article "US:761" := ⟨direct (fun _ => true) classified⟩

inductive Kind where
  | shortGain | longGain | gain1231 | charity | dividend | foreignTax | separate | ordinary
  deriving Repr, DecidableEq

structure Assignment where
  interestBP : Nat
  agreedBP : Option Nat
  substantialEconomicEffect : Bool
  deriving Repr, ToJson, FromJson

def portion (p : Assignment) :=
  if p.substantialEconomicEffect then p.agreedBP.getD p.interestBP else p.interestBP
def allocated (p : Assignment) (item : Int) :=
  California.portion item (portion p)
def pieces (p : Assignment) (items : List (Kind × Int)) :=
  items.map fun (k,n) => (k, allocated p n)

def assessed : Article "US:701" := ⟨direct (fun _ => true) (fun q : List Assignment × List (Kind × Int) =>
  ((0:Nat), q.1.map fun a => pieces a q.2))⟩

def separateItems : Article "US:702" := ⟨direct (fun t : Assignment × List (Kind × Int) =>
  portion t.1 ≤ 10000) (fun t => pieces t.1 t.2)⟩
def fees : Article "CA:17851.5" :=
  ⟨direct (fun b => StateOwner.entityScope b.kind b) StateOwner.charged⟩
def depreciation : Article "CA:17858" :=
  ⟨direct (fun q : Assignment × Nat => portion q.1 ≤ 10000) (fun q => allocated q.1 q.2)⟩

theorem itemized (p : Assignment) (xs : List (Kind × Int)) :
    (pieces p xs).map Prod.fst = xs.map Prod.fst := by simp [pieces,List.map_map,Function.comp_def]

inductive Cost where
  | personal | charity | foreign901 | otherState18006 | individual211 | operatingLoss172 | oilGas611 | trade

def partnershipDeduction (ca : Bool) : Cost → Bool
  | .otherState18006 => !ca
  | .trade => true
  | _ => false

def expense : Article "US:703" := ⟨direct (fun _ => true) (partnershipDeduction false)⟩
def taxHere : Article "CA:17853" := ⟨direct (fun _ => true) (partnershipDeduction true)⟩

/-- Distinct special-purpose definitions of majority and control.
    Interests include applicable constructive holdings. -/
structure Stake where
  profits : Nat
  capital : Nat

def majority (s : Stake) := s.profits > 5000 && s.capital > 5000
def connected (s : Stake) := s.profits > 5000 || s.capital > 5000
def principal (s : Stake) := s.profits ≥ 500 || s.capital ≥ 500

structure Period where
  permissionForBusinessPurpose : Option Nat
  years : List (Nat × Stake)
  principalCommonYear : Option Nat
  regulatoryYear : Option Nat

def yearOf (e : Period) :=
  let common := (e.years.find? (fun x => majority x.2)).map Prod.fst
  e.permissionForBusinessPurpose.getD
    (common.getD (e.principalCommonYear.getD (e.regulatoryYear.getD 1231)))

def closes : Article "US:706" := ⟨direct (fun _ => true) yearOf⟩

inductive Event where
  | ongoing (anyPartContinuesInPartnership : Bool)
  | mergerOrDivision (common : Stake)
def continuation : Event → Bool
  | .ongoing any => any
  | .mergerOrDivision group => majority group
def continues : Article "US:708" := ⟨direct (fun _ => true) continuation⟩

def oldTechnicalRepeal : Article "CA:17859" := ⟨direct (fun _ => true)
  (fun q : Nat × Bool => q.1 ≥ 2019 || (q.1 == 2018 && q.2))⟩

structure Mutual where
  equity : Stake
  relatedTwoPartnershipsOrPartner : Bool
  asPartner : Bool
  transferInSubstance : Bool
  guaranteedServicesOrCapital : Bool
  interestSale : Bool
  assetOtherThanCapitalForBuyer : Bool
  realized : Int

inductive Result where
  | guaranteedLimited61and162 | retainPartnership | postponeLoss (amount : Nat)
  | ordinary (amount : Nat) | nonpartnerTreatment
  deriving DecidableEq

def bilateral (x : Mutual) : Result :=
  if x.guaranteedServicesOrCapital then .guaranteedLimited61and162
  else if x.asPartner && !x.transferInSubstance then .retainPartnership
  else if !(connected x.equity && x.relatedTwoPartnershipsOrPartner) then .nonpartnerTreatment
  else if !x.interestSale && x.realized < 0 then .postponeLoss x.realized.natAbs
  else if x.realized > 0 && x.assetOtherThanCapitalForBuyer then .ordinary x.realized.toNat
  else .nonpartnerTreatment

def outsideSale : Article "US:707" := ⟨direct (fun _ => true) bilateral⟩

theorem different_tests :
    connected ⟨5000,5001⟩ = true ∧ continuation (.mergerOrDivision ⟨5000,5001⟩) = false ∧
      principal ⟨0,500⟩ = true := by decide +kernel

end TaxLaw.FirmPartner
