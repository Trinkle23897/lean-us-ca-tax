import TaxLaw.CompanyBusinessTests
import TaxLaw.RelatedBuybacks

namespace TaxLaw.CorporateEarningsLaw
open Lean

inductive ShareUse where
  | direct | ordinary | termination302 | control304 | exchange304 | termination304 | purchase338
  deriving Repr, DecidableEq, ToJson, FromJson
inductive ShareEdge where
  | via (link : Payout.Link)
  | fromS (held whole : Nat) (ownStock : Bool)
  | toS (held whole : Nat) (ownStock : Bool)
  | toIssuer (held whole : Nat)
  | exempt401aBeneficiary (intoTrust : Bool)
  deriving Repr, ToJson, FromJson
def shareLink : ShareEdge → Payout.Link
  | .via k => k
  | .fromS a d true => .fromCorporation a d
  | .fromS a d false => .fromPartnershipEstateOrS a d
  | .toS a d true | .toIssuer a d => .toCorporation a d
  | .toS .. => .toPartnershipEstateOrS
  | .exempt401aBeneficiary true => .toNonexemptTrust false 1 1
  | .exempt401aBeneficiary false => .fromNonexemptTrustToBeneficiary 1 1
def validEdge318 : ShareEdge → Bool
  | .fromS a d _ | .toS a d _ | .toIssuer a d => 0 < a && a ≤ d
  | .via (.toCorporation a d) | .via (.fromCorporation a d) => 0 < a && a ≤ d
  | e => Payout.linkOK (shareLink e)
def toOwnIssuer : ShareEdge → Bool
  | .toS _ _ true | .toIssuer .. => true
  | _ => false
def edgeFraction318 (u : ShareUse) (e : ShareEdge) : Nat × Nat :=
  match e with
  | .exempt401aBeneficiary _ => (0,1)
  | _ =>
    let k := shareLink e
    match u,k with
    | .direct,_ | .purchase338,.option => (0,1)
    | .termination302,.byRelative _ | .termination304,.byRelative _ => (0,1)
    | .control304,.fromCorporation a d => Payout.companyLink false false a d
    | .control304,.toCorporation a d =>
      if toOwnIssuer e && 2*a < d then (0,1) else Payout.companyLink false true a d
    | .exchange304,.fromCorporation a d | .termination304,.fromCorporation a d =>
      Payout.companyLink true false a d
    | .exchange304,.toCorporation a d | .termination304,.toCorporation a d =>
      Payout.companyLink true true a d
    | _,_ => Payout.fraction k
def pathFraction318 (u : ShareUse) (prior : Payout.Mode) : List ShareEdge → Nat × Nat
  | [] => (1,1)
  | e::es =>
    let next := Payout.direction (shareLink e)
    if Payout.canContinue prior next then
      let p := pathFraction318 u next es
      let q := edgeFraction318 u e
      (p.1*q.1,p.2*q.2)
    else (0,1)
theorem ordinary_paths_agree (prior : Payout.Mode) (links : List Payout.Link) :
    pathFraction318 .ordinary prior (links.map ShareEdge.via) = Payout.walk prior links := by
  induction links generalizing prior with
  | nil => rfl
  | cons k ks ih =>
    have eq : edgeFraction318 .ordinary (.via k) = Payout.fraction k := by cases k <;> rfl
    simp only [List.map_cons,pathFraction318,shareLink,Payout.walk,ih,eq]

-- Each outstanding block appears once. On a given block the paths must
-- cover nested claims to the same shares. Split disjoint or partially
-- overlapping claims into disjoint blocks first. [] as a path is direct
-- ownership. [] as the list of paths means no claim. Include independent
-- option paths even if a family path also reaches the same shares.
structure ShareBlock where
  id : Nat
  votes : Nat
  value : Nat
  common : Bool
  nonvotingLimitedPreferred : Bool
  preferred1504a4 : Bool
  paths : List (List ShareEdge)
  deriving Repr, FromJson, ToJson
structure ShareRegister where
  outstanding : List ShareBlock
  allClassesAndPathsVerifiedIncludingIntermediateOwnership : Bool
  disjointBlocksNestedPaths : Bool
  deriving Repr, FromJson, ToJson
def validShareRegister (r : ShareRegister) :=
  let keys := r.outstanding.map (·.id)
  r.allClassesAndPathsVerifiedIncludingIntermediateOwnership && r.disjointBlocksNestedPaths &&
    keys.eraseDups.length == keys.length && !keys.isEmpty && r.outstanding.all (fun b =>
      b.value > 0 && (!b.preferred1504a4 || b.nonvotingLimitedPreferred) &&
      (!b.nonvotingLimitedPreferred || (b.votes == 0 && !b.common)) &&
      b.paths.all (fun p => p.all validEdge318))
def heldBlock (u : ShareUse) (b : ShareBlock) : Rat :=
  b.paths.foldl (fun w path =>
    let p := pathFraction318 u .direct path
    max w ((p.1 : Rat)/p.2)) 0
inductive ShareWeight where
  | vote | allValue | common | value301 | value243
  deriving DecidableEq, Repr, FromJson, ToJson
def shareWeight (b : ShareBlock) : ShareWeight → Nat
  | .vote => b.votes
  | .allValue => b.value
  | .common => if b.common then b.value else 0
  | .value301 => if b.nonvotingLimitedPreferred then 0 else b.value
  | .value243 => if b.preferred1504a4 then 0 else b.value
def totalWeight (r : ShareRegister) (k : ShareWeight) :=
  (r.outstanding.map (fun b => shareWeight b k)).sum
def equityRatio (r : ShareRegister) (u : ShareUse) (k : ShareWeight) : Rat :=
  let owned := r.outstanding.foldl (fun a b => a+heldBlock u b*(shareWeight b k : Rat)) 0
  owned / (totalWeight r k : Rat)
def asStockHolding (r : ShareRegister) (u : ShareUse) (k : ShareWeight) : Payout.Holding :=
  let f := equityRatio r u k
  ⟨f.num.toNat,f.den⟩

-- Floor only at *inclusive* integer basis-point thresholds. The 80%
-- relative-decrease tests below use the exact ratios.
def shareFloorBP (r : ShareRegister) (u : ShareUse) (k : ShareWeight) :=
  let f := equityRatio r u k
  f.num.toNat*10000/f.den
def shareStake (r : ShareRegister) (u : ShareUse) (k : ShareWeight) : DRD.Stake :=
  ⟨shareFloorBP r u .vote,shareFloorBP r u k⟩
theorem floor_preserves_threshold (r : ShareRegister) (u : ShareUse) (k : ShareWeight) (bp : Nat) :
    bp ≤ shareFloorBP r u k ↔ bp*(equityRatio r u k).den ≤ 10000*(equityRatio r u k).num.toNat := by
  unfold shareFloorBP
  rw [Nat.le_div_iff_mul_le (equityRatio r u k).den_pos,Nat.mul_comm _ 10000]

def commonBlock (id votes value : Nat) (paths : List (List ShareEdge)) : ShareBlock :=
  ⟨id,votes,value,true,false,false,paths⟩
def simpleOwners (votes value : Nat) : ShareRegister :=
  ⟨[commonBlock 1 votes value [[]],commonBlock 2 (10000-votes) (10000-value) []],true,true⟩
def throughOption : ShareRegister :=
  let spouse := ShareEdge.via (.byRelative .partnerInMarriage)
  let child := ShareEdge.via (.byRelative .child)
  let call := ShareEdge.via .option
  ⟨[commonBlock 1 10 10 [[child,spouse],[call,spouse],[call,spouse]],
    commonBlock 2 80 80 [],commonBlock 3 10 10 [[]]],true,true⟩
theorem option_permits_onward_family_once :
    validShareRegister throughOption ∧
    shareFloorBP throughOption .ordinary .vote = 2000 ∧
    shareFloorBP throughOption .termination302 .vote = 1000 ∧
    shareFloorBP throughOption .purchase338 .vote = 1000 := by decide +kernel
theorem self_issuer_and_s_corp_exceptions :
    edgeFraction318 .control304 (.via (.toCorporation 1 20)) = (1,20) ∧
    edgeFraction318 .control304 (.toIssuer 1 20) = (0,1) ∧
    edgeFraction318 .ordinary (.fromS 1 20 false) = (1,20) ∧
    edgeFraction318 .ordinary (.fromS 1 20 true) = (0,1) ∧
    pathFraction318 .ordinary .direct [.toS 1 4 false,.fromS 1 4 false] = (0,1) :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
