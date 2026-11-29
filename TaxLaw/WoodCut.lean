import TaxLaw.MineInterests

namespace TaxLaw.Extraction
open Lean SourceReading

inductive BusinessAsset where
  | ordinaryTrade (realOrDepreciable heldLongerYear inventoryOr1231Exclusion : Bool)
  | qualified631
  | livestock (cattleOrHorse poultry eligiblePurpose : Bool) (months : Nat)
  | cropWithLand (business heldLongerYear sameTimeAndParty : Bool)
def on4797 : BusinessAsset → Bool
  | .ordinaryTrade b h i => b && h && !i
  | .qualified631 => true
  | .livestock large poultry purpose months =>
    !poultry && purpose && (if large then months ≥ 24 else months ≥ 12)
  | .cropWithLand x y z => x && y && z

/-- All items are recognized amounts after other ordinary recapture.
    priorRemaining means the unrecaptured *remainders* of five original
    losses after using older losses first. -/
structure Pool where
  casualtyGains : Nat
  casualtyLosses : Nat
  otherNet : Int
  priorRemainingOldestFirst : List Nat
  deriving Repr, ToJson, FromJson

structure Classification where
  dropsCasualty : Bool
  recognizedPool : Int
  recharacterized : Nat
  ordinary : Int
  longTerm : Nat
  priorStillUnusedBeforeExpiry : Nat
  deriving Repr, ToJson, DecidableEq

def netBusiness (p : Pool) :=
  let casualty := (p.casualtyGains:Int)-p.casualtyLosses
  let net := p.otherNet + max 0 casualty
  let old := p.priorRemainingOldestFirst.sum
  let u := min net.toNat old
  Classification.mk (casualty < 0) net u (min 0 casualty + min 0 net + u) (net.toNat-u) (old-u)

def pooled : Article "US:1231" :=
  ⟨direct (fun x : List BusinessAsset × Pool => x.2.priorRemainingOldestFirst.length ≤ 5)
    (fun x => (x.1.map on4797,netBusiness x.2))⟩

theorem reconciles (q : Pool) :
    (netBusiness q).ordinary+(netBusiness q).longTerm =
        q.otherNet+q.casualtyGains-q.casualtyLosses := by
  simp only [netBusiness]; omega

inductive Timber where | cut | transfer | coalOrIron
  deriving DecidableEq, Repr, ToJson, FromJson

structure LandUse where
  way : Timber
  heldMoreThanOneYear : Bool
  naturalTimberOrOrnamentalEvergreenOverSix : Bool
  cutForSaleOrBusinessAndEffectiveElection : Bool
  outrightOrRetained : Bool
  qualifyingMineRetained : Bool
  minedByOwnerOrPartner : Bool
  relatedLossDisallowedOrSameControl : Bool
  subchapterGOnly : Bool
  capitalRateLower : Bool
  januaryValue : Nat
  basis : Nat
  disallowed272 : Nat
  netRealization? : Option Nat
  deriving Repr, ToJson, FromJson

def gets631 (s : LandUse) :=
  s.heldMoreThanOneYear && (match s.way with
  | .cut => s.naturalTimberOrOrnamentalEvergreenOverSix && s.cutForSaleOrBusinessAndEffectiveElection
  | .transfer => s.naturalTimberOrOrnamentalEvergreenOverSix && s.outrightOrRetained
  | .coalOrIron => s.qualifyingMineRetained &&
      !s.minedByOwnerOrPartner && !s.relatedLossDisallowedOrSameControl && !s.subchapterGOnly)

structure TimberGains where
  qualifying : Int
  costAfterCut : Option Nat
  ordinaryOnSubsequentSale : Option Int
  deniesPercentage : Bool
  deriving DecidableEq, Repr, ToJson

def extract (s : LandUse) : Option TimberGains := do
  guard (gets631 s)
  if s.way == .cut then
    return ⟨(s.januaryValue:Int)-s.basis,some s.januaryValue,s.netRealization?.map (fun x =>
      (x:Int)-s.januaryValue),false⟩
  let price ← s.netRealization?
  let rock := s.way == .coalOrIron
  return ⟨(price:Int)-s.basis-(if rock then s.disallowed272 else 0 : Nat),
           none,none,rock && s.capitalRateLower⟩

def timber : Article "US:631" := ⟨direct gets631 extract⟩

structure Harvest where
  transaction : LandUse
  before : Pool
  yearOwnershipElectionsAndAmountsChecked : Bool
  deriving Repr, ToJson, FromJson

structure Combined where
  sale : TimberGains
  classification : Classification
  allOrdinary : Int
  deriving Repr, ToJson, DecidableEq

def harvest (x : Harvest) : Except String Combined := do
  if !x.yearOwnershipElectionsAndAmountsChecked || x.before.priorRemainingOldestFirst.length > 5 then
    throw "Confirm §631 interest, holding period, election, costs, remaining prior five losses and exclusions"
  let some g := extract x.transaction | throw "§631 does not resolve this disposition"
  let w := netBusiness {x.before with otherNet := x.before.otherNet + g.qualifying}
  return ⟨g,w,w.ordinary + g.ordinaryOnSubsequentSale.getD 0⟩

def wood (earlier : Nat) (sale : Bool := false) : Harvest :=
  ⟨⟨.cut,true,true,true,false,false,false,false,false,true,4000*350,4000*40,0,
    if sale then some 1500000 else none⟩,⟨0,0,0,[0,0,earlier,0,0]⟩,true⟩

theorem example544 :
    extract (wood 0).transaction = some ⟨1240000,some 1400000,none,false⟩ ∧
    (netBusiness ⟨12000,14000,1240000,[30000]⟩).ordinary = 28000 ∧
    on4797 (.livestock true false true 23) = false := by decide +kernel

end TaxLaw.Extraction
