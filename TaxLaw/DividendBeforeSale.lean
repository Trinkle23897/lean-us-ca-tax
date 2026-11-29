import TaxLaw.PreferredAndRedeemed
namespace TaxLaw.ReplacementLaw
open Lean
open California (Date)
open Disposition (DividendFacts ShareAdjustment)
-- A single homogeneous common-stock lot purchased by an ordinary
-- domestic corporation. One cash dividend; no preferred, earnings
-- exceptions, aggregation, debt, reduced risk, or special gain.
structure CorporateLot where
  commonTaxableCashDividendAndUnadjustedSaleOnly : Bool
  other2025ProfitAllInCalifornia : Nat
  qualifyingUSCorporationStake : DRD.Stake
  commonBasis : Nat
  cashDividend : Nat
  acquired : Date
  firstAnnouncement : Date
  exDividend : Date
  received : Date
  sold : Date
  netSaleProceeds : Nat
 deriving Repr,ToJson,FromJson
def validDividend (q : CorporateLot) :=
 q.commonTaxableCashDividendAndUnadjustedSaleOnly &&
 q.acquired.valid && (ISO.afterMonths q.acquired 24).valid && q.firstAnnouncement.valid &&
 q.exDividend.valid2025 && q.received.valid2025 && q.sold.valid2025 &&
 q.acquired.stamp≤q.firstAnnouncement.stamp && q.firstAnnouncement.stamp≤q.exDividend.stamp &&
 q.exDividend.stamp≤q.received.stamp && q.received.stamp≤q.sold.stamp &&
 q.cashDividend>0 && 0<q.commonBasis && q.commonBasis≤q.netSaleProceeds &&
 q.qualifyingUSCorporationStake.voteBP<5000 && q.qualifyingUSCorporationStake.valueBP<5000
def qualifies (q : CorporateLot) : DRD.Domestic :=
 let s:=q.qualifyingUSCorporationStake
 ⟨true,true,false,false,s,⟨s,false,0,q.commonBasis,0⟩,⟨q.acquired,q.exDividend,q.sold,0,false⟩,q.cashDividend,0⟩
def paidCash (q : CorporateLot) : DividendEarnings :=
 ⟨true,⟨q.cashDividend,0,0,0,0,0,0⟩,q.commonBasis,q.cashDividend,0⟩
def received (q : CorporateLot) : Payout.Shareholder :=
 Payout.distribution (paidCash q).valueAtDistribution q.commonBasis q.cashDividend 0
def ordinaryFacts (x : CorporateLot) : DividendFacts :=
 { corporateRecipient:=true, purchased:=true, currentBasis:=x.commonBasis, basisWithout1059:=x.commonBasis,
   electedProvenValueDayBefore:=none, preferred:=false, otherExDates:=[],exDay:=civilDay x.exDividend,
   yearOfReceipt:=x.received.year,cash:=x.cashDividend,distributedFMV:=0,sec301b2:=0,sec24452b:=0,
   grossInclusion:=(received x).dividend,
   allowed243or245or245A:=(DRD.domestic (qualifies x)).available,allowed24402:=(DRD.ordinaryCA x.qualifyingUSCorporationStake x.cashDividend).2,
   overTwoYearsBeforeEarliestDeclarationAnnouncementOrAgreement:=(ISO.afterMonths x.acquired 24).stamp<x.firstAnnouncement.stamp,
   heldFromInceptionNoOutsideEarningsConsistentWithPurpose:=false,qualifying243NoOutsideGroupEarnings:=false,
   redemptionPartialLiquidationOrNonProRata:=false,optionsOr304CausedDividend:=false,
   decliningRateOrExcessIssuePriceOrAvoidanceStructure:=false,fixedAtLeastAnnualNoArrearsWhenAcquired:=false,
   actualRateAtMost15:=false,overFiveYears:=false,disposed:=true,excessOverStatedLessEarlierReductions:=0 }
def retained (q : CorporateLot) : ShareAdjustment → Nat × Nat
 | .adjust _ b _ g _=>(b,g)
 | _=>(q.commonBasis,0)
def contribution (ca : Bool) (q : CorporateLot) (a : ShareAdjustment) : Int :=
 let (basis,gain):=retained q a
 (q.cashDividend:Int) - allowedDividend ca (ordinaryFacts q) + gain + q.netSaleProceeds - basis
theorem contribution_once (ca : Bool) (q : CorporateLot) (a : ShareAdjustment)
 (h : Consequence ca (ordinaryFacts q) a) :
 contribution ca q a = (q.cashDividend:Int)+q.netSaleProceeds-q.commonBasis -
    (if a=.unchanged then allowedDividend ca (ordinaryFacts q) else 0) := by
 have eqn:(received q).dividend=q.cashDividend:=by
   simp [received,paidCash,Payout.distribution,Payout.amount]
 have lim:allowedDividend ca (ordinaryFacts q)≤q.cashDividend:=by
   have k:=h.1
   simp only [reliable,Bool.and_eq_true,decide_eq_true_eq] at k
   exact eqn ▸ k.1.2
 rcases h.2 with h|⟨_,_,g⟩
 · simp [contribution,retained,h.2];omega
 · have k:¬Disposition.preferredProtection (ordinaryFacts q):=by simp [Disposition.preferredProtection,ordinaryFacts]
   have k1:Disposition.grossDividend ca (ordinaryFacts q)=q.cashDividend:=by simp [Disposition.grossDividend,ordinaryFacts]
   have basis:(ordinaryFacts q).currentBasis=q.commonBasis:=rfl
   have u:untaxed ca (ordinaryFacts q)=allowedDividend ca (ordinaryFacts q):=by
     simp only [untaxed,k1,show (ordinaryFacts q).grossInclusion=q.cashDividend from eqn]
     omega
   simp [g,contribution,newShare,retained,reduction,k,u,basis];omega
def commonExample (extra : Nat) : CorporateLot :=
 ⟨true,700000,⟨2000,2000⟩,1000000+extra,100000,⟨2024,7,1⟩,⟨2025,8,4⟩,
   ⟨2025,8,12⟩,⟨2025,8,25⟩,⟨2025,9,22⟩,1100000⟩
end TaxLaw.ReplacementLaw
