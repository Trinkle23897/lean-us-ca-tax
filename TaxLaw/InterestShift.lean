import TaxLaw.CommunityAllocation
namespace TaxLaw.OrdinaryBase
open Lean
open Personal
-- A residual interest item on principal held under community
-- law. The spouse omitted only the half properly taxable to
-- that spouse. It is still assigned to that spouse by §879(a)(4).
structure InterestRecord where
  claimantSeparateWages : Nat
  otherSeparateWages : Nat
  halfInterest : Nat
  establishedNoKnowledgeOrReason : Bool
  inequityEstablished : Bool
  verifiedSeparateReturnsCommunityPrincipalAndNoOtherItemsOrDiscretionaryRelief : Bool
  deriving Repr,ToJson,FromJson
def separateFacts (x : InterestRecord) : Returns.Separate :=
  ⟨true,true,x.establishedNoKnowledgeOrReason,x.inequityEstablished,false,false,true⟩
def firstInterest (ca : Bool) (x : InterestRecord) :=
  let s := separateFacts x
  let shift := if ca then (Returns.omission s).shiftToOther
               else (federalOmission s false).mustIncludeInsteadInOtherSpouse
  if shift then 0 else x.halfInterest
def interestBy (ca first : Bool) (x : InterestRecord) :=
  if first then firstInterest ca x else 2*x.halfInterest-firstInterest ca x
theorem revenue_after_shift (ca : Bool) (x : InterestRecord) :
    interestBy ca true x + interestBy ca false x = 2*x.halfInterest ∧
    (interestBy false true x = x.halfInterest ∧
      interestBy true true x =
        if x.establishedNoKnowledgeOrReason && x.inequityEstablished then 0 else x.halfInterest) := by
  simp [interestBy,firstInterest,Returns.omission,federalOmission,Definitions.shared,separateFacts]; grind

def amendedInterest (x : InterestRecord) (first : Bool) : Input :=
  let u := interestBy false first x
  let c := interestBy true first x
  let h : TaxCode.Individual.Household := {
    filing := .mfs,head := ⟨41,false⟩,taxableInterest := u,
    wages := if first then x.claimantSeparateWages else x.otherSeparateWages }
  let facts := {Community.resident with
    adjustments := {otherAdditions := (c-u:Nat),otherSubtractions := (u-c:Nat)}}
  {base := ⟨2025,[],h,facts,some false,some false⟩}
structure AmendedPair where
  usClaimantInterest : Nat
  caClaimantInterest : Nat
  first : Output
  second : Output
  combined : Int
  deriving Repr,ToJson

def resolveInterest (x : InterestRecord) : Except String AmendedPair := do
  if !x.verifiedSeparateReturnsCommunityPrincipalAndNoOtherItemsOrDiscretionaryRelief ||
      min x.claimantSeparateWages x.otherSeparateWages < 40000 || x.halfInterest == 0 then
    throw "Resolve residency, both separate wage classifications, residual community interest, omissions and agency findings"
  let (p,q) ← separatePair (amendedInterest x true) (amendedInterest x false)
  if p.california.worldAGI ≠ x.claimantSeparateWages+interestBy true true x ||
      q.california.worldAGI ≠ x.otherSeparateWages+interestBy true false x then
    throw "State interest amounts do not agree"
  return ⟨interestBy false true x,interestBy true true x,p,q,p.netTax+q.netTax⟩
def omittedBank (known : Bool) : InterestRecord :=
  ⟨55000,100000,9500,!known,true,true⟩
end TaxLaw.OrdinaryBase
