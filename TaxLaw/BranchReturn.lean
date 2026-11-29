import TaxLaw.BranchEarnings
namespace TaxLaw.International
open Lean

structure Branch where
  trading : ForeignProfit
  received : Passive
  equityAfter884d2Exclusions : NetEquity
  transferred : RealShare
  independentCANetAfterAllAllocations : Int
  deductibleAllocableState : Corp.StateDeduction
  fullYearFranchiseNoOtherAdjustmentsOrTreatyBenefits : Bool
  deriving Repr, ToJson, FromJson
structure CombinedBranch where
  realtyTaxable : Bool
  eciStock : Nat
  collectedAtSaleCents : Nat
  caAllowanceFederally : Nat
  taxableOrdinary : Nat
  section882 : Nat
  passiveTaxCents : Nat
  section884 : BranchDuties
  federal : Nat
  california : Int
  twoTaxes : Int
  balanceIfOnlySalePaymentCents : Int
  deriving Repr, DecidableEq, ToJson
def passiveOK (v : Passive) :=
  v.ordinaryRateBPAfterTreaty ≤ 3000 &&
  match v.classification with
  | .socialBenefit | .qualifyingAnnuity | .wagering871j => false
  | .portfolioTest t => t.largestEffectiveShare.valid
  | .existing8020 a => a.valid
  | _ => true
def validateStock (s : RealShare) :=
  s.noOtherECIOrExemptions && s.seller.maximumOwnedAfterAttribution.valid &&
  s.amountRealized ≥ s.costAndExpenses && s.seller.domesticCorporationInterestNotJustDebt &&
  !s.seller.directUSorVirginIslandsLand && !s.seller.pensionOrQualifiedShareholderFullyExcepted &&
  s.seller.valuationsShorterHoldingOrFiveYears.all
    (fun a => a.usRealInterests+a.otherRealty+a.businessRemainder > 0) &&
  !(s.seller.isREIT && s.seller.noCurrentAndAllPriorCleansedAndNoPriorQIEOrPredecessor)

def corporateBranch (x : Branch) : Except String CombinedBranch := do
  let f := x.trading
  let v := x.equityAfter884d2Exclusions
  let s := x.transferred
  if !x.fullYearFranchiseNoOtherAdjustmentsOrTreatyBenefits || !validateStock s ||
     !f.trueAccurateTimelyReturn || v.branchRateBP > 3000 || v.applicableExcessInterestRateBP > 3000 ||
     (!v.qualifiedResidentAndIncomeTreaty && v.branchRateBP < 3000) || !passiveOK x.received then
    throw "Ordinary foreign C corporation with a California franchise. Verify all section 897 share history, status and anti-abuse rules, 1120-F timely return, allocable expenses, treaty documents, isolated passive receipt, ECEP excluding section 884(d)(2), net equity, excess interest and independent CA source. No special tax, loss or credit."
  let cal := (Corp.assessed (Corp.parameters Cases.company.state .franchise
                   x.independentCANetAfterAllAllocations) false).tax
  let st := Corp.deduct x.deductibleAllocableState cal
  let gain := taxableShareGain s
  let ti := taxableECI f gain st
  let regular := (California.Equity.federal1120 ti).toNat
  let other := taxNEC x.received true 0
  let extra := branchTaxes v
  let total := regular+(other+50)/100+(extra.profitsTaxCents+50)/100+(extra.excessTaxCents+50)/100
  let full := cal+total
  return ⟨taxable897 s.seller,gain,shareHeld s,st,ti,regular,other,extra,total,cal,
    full,100*full-shareHeld s⟩

def foreignStock (bp : Nat) (reit := false) (traded := true) (invest := true) : Branch :=
  let financing : Lender := ⟨true,false,⟨9,100⟩,false,false,false⟩
  ⟨⟨270000,100000,0,true⟩,⟨.portfolioTest financing,20000,3000⟩,
   ⟨[⟨50000,10000⟩],100000,160000,if invest then 230000 else 70000,6000,4000,false,3000,3000⟩,
   shareSold bp reit traded,140000,.paidOrAccrued 5304,true⟩
end TaxLaw.International
