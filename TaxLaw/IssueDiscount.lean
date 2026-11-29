import TaxLaw.PropertyRevenue
namespace TaxLaw.Markets
open Lean SourceReading

-- Exact integer comparison. At equality the discount is NOT de minimis.
def discount (redemption raw fullYears : Nat) :=
  if 400*raw < redemption*fullYears then 0 else raw
theorem equality_counts (r d n : Nat) (h : 400*d = r*n) : discount r d n = d := by
  simp [discount,h]

inductive Placement where
  | publicCash (firstSubstantialPriceExcludingBrokers : Nat)
  | privateCash (firstBuyer : Nat)
  | establishedProperty (marketValue : Nat)
  | property (principal1274 : Option Nat)
def issuePrice (p : Placement) (redemption : Nat) := match p with
  | .publicCash x | .privateCash x | .establishedProperty x => x
  | .property y => y.getD redemption
def originalDiscount : Article "US:1273" :=
  ⟨direct (fun _ : Placement × Nat × Nat => true) (fun x =>
    let r := x.2.1
    let p := issuePrice x.1 r
    (p, discount r (r-p) x.2.2))⟩
def startingDate (firstPublic soldByIssuer exchange : Nat) : Placement → Nat
  | .publicCash _ => firstPublic
  | .privateCash _ => soldByIssuer
  | _ => exchange
def definitionOfDebt : Article "US:1275" :=
  ⟨direct (fun _ : Placement × Nat × Nat × Nat × Bool × Bool × Bool => true)
   (fun (p,u,s,e,publiclyOffered,under103,independentOfHolder) =>
      (if publiclyOffered then u else startingDate u s e p,under103 || independentOfHolder))⟩

structure SellerNote where
  soldPropertyOutsideNew38 : Bool
  statedPrincipalRelatedSeries : Nat
  aggregatePrincipalAndInterestAndOtherConsideration : Nat
  amountAtMaturity : Nat
  thisStatedPrincipal : Nat
  adequateInterest : Bool
  applicableSemiannualRateBps : Nat
  presentValueAtRequiredRate : Nat
  potentialAbuseNetFMV : Option Nat
  exceedsSixMonths : Bool
  eligibleFarmSellerPriceCeiling : Option Nat
  principalResidenceOrMarketOrContingent1235Or483e : Bool
  nonaccrualNondealer : Bool
  jointCashElection : Bool
  deriving Repr, ToJson, FromJson
def qualifiedNote (x : SellerNote) :=
  x.soldPropertyOutsideNew38 && x.statedPrincipalRelatedSeries ≤ 7296700
def semiannualTestRate (x : SellerNote) :=
  if qualifiedNote x then min x.applicableSemiannualRateBps 900 else x.applicableSemiannualRateBps
def notePrincipal (x : SellerNote) :=
  if x.adequateInterest then x.thisStatedPrincipal
  else x.potentialAbuseNetFMV.getD x.presentValueAtRequiredRate
def beforeElection (x : SellerNote) :=
  x.amountAtMaturity > notePrincipal x && x.exceedsSixMonths &&
  !x.eligibleFarmSellerPriceCeiling.any (fun n => n ≤ 1000000) &&
  x.aggregatePrincipalAndInterestAndOtherConsideration > 250000 &&
  !x.principalResidenceOrMarketOrContingent1235Or483e
def payAsCash (x : SellerNote) :=
  qualifiedNote x && x.statedPrincipalRelatedSeries ≤ 5211900 &&
    x.nonaccrualNondealer && x.jointCashElection && beforeElection x
def issue1274 (x : SellerNote) :=
  if beforeElection x && !payAsCash x then some (notePrincipal x) else none
def propertyNote : Article "US:1274" :=
  ⟨checked beforeElection payAsCash (fun x => some (notePrincipal x)) (fun _ => none) issue1274 (by
    intro x h; cases c : payAsCash x <;> simp [issue1274,h,c])⟩
def rateLimit2025 : Article "US:1274A" :=
  ⟨direct qualifiedNote (fun x => (semiannualTestRate x,payAsCash x))⟩
theorem switch_both_methods (x : SellerNote) (yes : payAsCash x) :
    x.jointCashElection ∧ issue1274 x = none ∧ semiannualTestRate x ≤ 900 := by
  simp only [payAsCash,Bool.and_eq_true] at yes
  have c : payAsCash x := by simp [payAsCash,yes]
  simp [semiannualTestRate,issue1274,c,yes,Nat.min_le_right]

-- Net present value of one fixed payment in n half-years, no
-- intermediate rounding. This does not select an AFR table.
def scaled (n top bottom : Nat) := (2*n*top+bottom)/(2*bottom)
def onePresent (amount basisPoints periods : Nat) :=
  scaled amount (20000^periods) ((20000+basisPoints)^periods)
end TaxLaw.Markets
