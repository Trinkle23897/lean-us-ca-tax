import TaxLaw.PractitionerAdvice
namespace TaxLaw.TraderRights
open Procedure SourceReading Merchants Lean
inductive CivilGround where
  | lien6325KnowingOrNegligent | irsCollectionRecklessOrIntentional | irsCollectionNegligent
  | willfulBankruptcyCollection362or524 | californiaRecklessPublishedProcedures
  deriving ToJson, FromJson, DecidableEq, Repr
structure Harm where
  basis : CivilGround
  accrues : Date
  brought : Date
  courtFindsExhaustion : Bool
  actualDirectEconomicCents : Nat
  mitigatableOrCaliforniaJudicialReductionCents : Nat
  courtAllowedCostCents : Nat
  stateCaseFrivolous : Bool
  findingOfLiability : Bool
  stateTimingAndVenueOrFederalPrerequisitesEstablished : Bool
  deriving Repr, ToJson, FromJson
def us (h : Harm) := h.basis != .californiaRecklessPublishedProcedures
def federalLimit : CivilGround → Option Nat
  | .irsCollectionNegligent => some 10000000
  | .irsCollectionRecklessOrIntentional | .willfulBankruptcyCollection362or524 => some 100000000
  | _ => none
def mayAward (x : Harm) := x.stateTimingAndVenueOrFederalPrerequisitesEstablished && x.findingOfLiability &&
  (!us x || (x.courtFindsExhaustion && withinMonths x.accrues 24 x.brought))
structure Judgment where
  forum : String
  claimsDeadlineUnderSection : Option Date
  limitCents : Option Nat
  entitledOnFindings : Bool
  awardCents : Nat
  possibleFrivolousPenaltyLimitCents : Nat
  deriving ToJson, DecidableEq, Repr
def judgment (x : Harm) : Judgment :=
  let cap := federalLimit x.basis
  let raw := x.actualDirectEconomicCents - x.mitigatableOrCaliforniaJudicialReductionCents + x.courtAllowedCostCents
  ⟨if !us x then "CA Superior" else
     if x.basis == .willfulBankruptcyCollection362or524 then "Bankruptcy" else "US District",
   if us x then some (months x.accrues 24) else none,cap,mayAward x,
   if mayAward x then min (cap.getD raw) raw else 0,if !us x && x.stateCaseFrivolous then 1000000 else 0⟩
def lienDamages : Article "US:7432" :=
  ⟨direct (fun h => h.basis == .lien6325KnowingOrNegligent) judgment⟩
def otherDamages : Article "US:7433" :=
  ⟨direct (fun h => (federalLimit h.basis).isSome) judgment⟩
def taxDmg : Article "CA:7099" := ⟨direct (fun x => !us x) judgment⟩
def incomeDmg : Article "CA:21021" := ⟨taxDmg.rule⟩
def damagesCheck (h : Harm) : Except String Judgment := do
  if !h.accrues.valid || !h.brought.valid2025 || h.accrues.stamp > h.brought.stamp ||
     h.mitigatableOrCaliforniaJudicialReductionCents > h.actualDirectEconomicCents ||
     !h.stateTimingAndVenueOrFederalPrerequisitesEstablished then
    throw "Verify applicable alternative remedies, jurisdiction, exhaustion, admissible costs and any tolling."
  return judgment h
def damagesCase (basis : CivilGround) : Harm :=
  ⟨basis,⟨2023,11,30⟩,⟨2025,9,15⟩,true,135000000,12000000,1500000,false,true,true⟩
theorem binds_cap (h : Harm) (c : Nat) (lim : federalLimit h.basis = some c) :
    (judgment h).awardCents ≤ c ∧ (h.courtFindsExhaustion = false → (judgment h).awardCents = 0) := by
  simp only [judgment,lim,Option.getD_some,mayAward,us]
  cases b : h.basis <;> simp [b,federalLimit] at lim <;> grind
end TaxLaw.TraderRights
