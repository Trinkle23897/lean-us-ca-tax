import TaxLaw.InstallmentConsequences
namespace TaxLaw.EntityIncomeLaw
open Lean
structure DeferredSale where
   obligation : Accounts.Large
   thisNoteStillOutstanding : Bool
   sCorporation : Bool
   financial : Bool
   closingInterestBP : Nat
   maximumFederalRateBP : Nat
   saleAndNoteAggregationConfirmed : Bool
   deriving Repr, ToJson, FromJson

def stateCorporateMaximum (s : DeferredSale) :=
   if s.sCorporation then (if s.financial then 350 else 150) else SmallFirm.cRate true s.financial

def saleRate (ca : Bool) (x : DeferredSale) :=
   if ca then stateCorporateMaximum x else x.maximumFederalRateBP

def interestApplies (s : DeferredSale) :=
   let x := s.obligation
   s.thisNoteStillOutstanding && Accounts.relevant x && x.outstandingAtOriginationYearEnd &&
      x.originFaceGrouped>5000000

def deferredCharge (ca : Bool) (s : DeferredSale) :=
   if !s.saleAndNoteAggregationConfirmed then none else
   some (if s.thisNoteStillOutstanding then
     Accounts.surcharge s.obligation (saleRate ca s) s.closingInterestBP else 0)

theorem origination_fraction_survives (ca : Bool) (x : DeferredSale) (n : Nat) :
   deferredCharge ca x=some n ↔
   x.saleAndNoteAggregationConfirmed ∧
    let face := x.obligation.originFaceGrouped
    (¬interestApplies x ∧ n=0) ∨
    (interestApplies x ∧ n=DRD.ratio ((face-5000000)*x.closingInterestBP*saleRate ca x)
                                     (face*100000000) x.obligation.unrecognizedNow) := by
    simp [deferredCharge,interestApplies,Accounts.surcharge]; grind

def decemberCharge : DeferredSale :=
   ⟨Accounts.abc 6000000,true,false,false,700,2100,true⟩

structure PledgedNote where
   sale : Accounts.Large
   securedBySaleObligation : Bool
   securityDay : Nat
   borrowingDay : Nat
   unreceivedPrincipal : Nat
   netProceeds : Nat
   principalLaterReceived : Nat
   deriving Repr,ToJson,FromJson

def pledgeAmounts (p : PledgedNote) :=
   let day := max p.securityDay p.borrowingDay
   let received := if p.securedBySaleObligation then
      Accounts.securityPayment p.sale p.securityDay p.borrowingDay day p.unreceivedPrincipal p.netProceeds else 0
   (if received>0 then some day else none,received,p.principalLaterReceived-received)

theorem unrelated_to_five_million (p : PledgedNote) (v : Option Nat × Nat × Nat) :
    some (pledgeAmounts p) = some v ↔
    let applies := p.securedBySaleObligation ∧ Accounts.relevant p.sale
    v.2.1 = (if applies then min p.netProceeds p.unreceivedPrincipal else 0) ∧
    v.2.2 = p.principalLaterReceived-v.2.1 ∧
    v.1 = (if v.2.1 = 0 then none else some (max p.borrowingDay p.securityDay)) := by
    rcases v with ⟨_,_,_⟩
    simp [pledgeAmounts,Accounts.securityPayment]; grind

def pledgeBoundary (price : Nat) : PledgedNote :=
   ⟨⟨price,false,false,false,true,115000,75000⟩,true,20250801,20250603,110000,45000,48000⟩

structure TimesharePeriod where
   under453l2B : Bool
   paymentInDispositionYear : Bool
   attributedTaxExcludingThisCharge : Nat
   saleAFRbp : Nat
   fullHalfYears : Nat
   exactSixMonthIntervals : Bool
   deriving Repr,ToJson,FromJson

def dealerInterest (x : TimesharePeriod) : Option Nat :=
    if !x.under453l2B || x.paymentInDispositionYear then some 0
    else if x.exactSixMonthIntervals && x.fullHalfYears>0 && x.fullHalfYears≤200 then
        let denom := 20000^x.fullHalfYears
        some (DRD.ratio ((20000+x.saleAFRbp)^x.fullHalfYears-denom) denom x.attributedTaxExcludingThisCharge)
    else none

theorem sale_rate_compounded (x : TimesharePeriod) (v : Nat) :
    dealerInterest x=some v ↔
    let charge := x.under453l2B ∧ ¬x.paymentInDispositionYear
    let k := x.fullHalfYears
    (¬charge ∧ v=0) ∨
     (charge ∧ x.exactSixMonthIntervals ∧ 0<k ∧ k≤200 ∧
       v=DRD.ratio ((20000+x.saleAFRbp)^k-20000^k) (20000^k) x.attributedTaxExcludingThisCharge) := by
     simp [dealerInterest]; grind
end TaxLaw.EntityIncomeLaw
