import TaxLaw.RecaptureOfLand
import TaxLaw.ForeignFunds
namespace TaxLaw.AssetCharacterLaw
open Lean
open Markets (ForeignShares)
deriving instance Repr,ToJson,FromJson for ForeignShares
structure Foreign where
 shares : ForeignShares
 yearBegins : California.Date
 saleDate : California.Date
 domesticCorporation : Bool
 heldAtLeastAYear : Bool
 deriving Repr,FromJson,ToJson
structure Dividend where
 activeSection : Bool
 taxableDividend : Nat
 /-- First tax plus long-gain tax on the second amount. -/
 components : Option (Nat × Nat)
 treatedAsDividendFor245A : Nat
 deriving DecidableEq, Repr,ToJson
def datesForeign (p : Foreign) :=
 p.yearBegins.valid && p.saleDate.valid && p.yearBegins.stamp≤p.saleDate.stamp
def disallow (businessCA : Bool) (p : Foreign) :=
 businessCA && p.yearBegins.stamp≥19900101 && p.saleDate.stamp>19900820
def permittedForeign (businessCA : Bool) (p : Foreign) :=
 datesForeign p && p.shares.maximumVoteWhileControlledInFiveYears.valid &&
    (!businessCA || p.domesticCorporation) && !(p.domesticCorporation && p.shares.individualLongCapitalAsset)
def useRule (c : Bool) (p : Foreign) :=
 !disallow c p && Markets.required1248 p.shares
def foreign (businessCA : Bool) (p : Foreign) :=
 let y:=useRule businessCA p
 let amount:=if y then Markets.dividend1248 p.shares else 0
 if permittedForeign businessCA p then some (Dividend.mk y amount
     (if y then Markets.ceiling1248 p.shares else none)
     (if p.domesticCorporation && p.heldAtLeastAYear then amount else 0)) else none
theorem taxable_only_once (c : Bool) (p : Foreign) (v : Dividend) :
 foreign c p=some v ↔ permittedForeign c p ∧
  (v.activeSection=true ↔ ¬disallow c p ∧ Markets.required1248 p.shares) ∧
  v.taxableDividend=(if v.activeSection then
     min p.shares.gainAfter1248g2Exclusions (p.shares.provenAttributableEP.getD p.shares.gainAfter1248g2Exclusions) else 0) ∧
  v.components=(if v.activeSection then Markets.ceiling1248 p.shares else none) ∧
  v.treatedAsDividendFor245A=(if p.domesticCorporation && p.heldAtLeastAYear then v.taxableDividend else 0) := by
 cases v; simp [foreign,Markets.dividend1248,useRule];grind
def actualSale (n : Nat) : Foreign :=
 ⟨⟨true,⟨n,1000⟩,false,36000,some 29000,false,none⟩,⟨2025,1,1⟩,⟨2025,11,12⟩,true,true⟩

/-- Test one traceable E&P portion, including a lower-tier CFC.
    Split previously excluded inclusions first. Historical citations
    carry the versions specified in (d), not their modern names. -/
structure Earnings where
 firstDayOfYear : Nat
 attributableWhileHeldAndControlled : Bool
 lowerTier : Bool
 owned958a2ThroughSoldStock : Bool
 tenPercentWhileControlledInFiveYears : Bool
 prior951NetOf959 : Bool
 prior1293NetOf1293c : Bool
 historicalLessDeveloped : Bool
 taxableUSSourceAndTrade : Bool
 taxableECI : Bool
 treatyExemptOrReduced : Bool
 foreignTradeFSC : Bool
 nonexempt923a2OrExemptOnlyUnder923a4 : Bool
 usedUnder1248f : Bool
 deriving Repr,ToJson,FromJson
def eExcluded (q : Earnings) :=
 q.usedUnder1248f || q.prior951NetOf959 || q.prior1293NetOf1293c ||
 (q.historicalLessDeveloped && q.firstDayOfYear<19760101) ||
 (!q.treatyExemptOrReduced && (if q.firstDayOfYear<19670101 then q.taxableUSSourceAndTrade else q.taxableECI)) ||
 (q.foreignTradeFSC && !q.nonexempt923a2OrExemptOnlyUnder923a4)
def included (q : Earnings) :=
 q.firstDayOfYear>19621231 && q.attributableWhileHeldAndControlled &&
  (!q.lowerTier || (q.owned958a2ThroughSoldStock && q.tenPercentWhileControlledInFiveYears)) && !eExcluded q
theorem lower_tiers (q : Earnings) (v : Bool) :
 some (included q)=some v ↔
  (v=true ↔ 19621231<q.firstDayOfYear ∧ q.attributableWhileHeldAndControlled ∧
   (q.lowerTier→q.owned958a2ThroughSoldStock ∧ q.tenPercentWhileControlledInFiveYears) ∧ ¬eExcluded q) := by
 cases v <;>simp [included] <;>grind
def treaty (reduced : Bool) : Earnings :=
 ⟨20210101,true,true,true,true,false,false,false,false,true,reduced,false,false,false⟩
end TaxLaw.AssetCharacterLaw
