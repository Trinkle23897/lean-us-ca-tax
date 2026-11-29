import TaxLaw.MortgageDates
import TaxLaw.MovingRules
namespace TaxLaw.FinancingLaw
open Lean
open Issue
-- One §103 issue, 2025 California resident. Other tax-free additions
-- and offsets excluded, and the financing statement is evaluated for
-- this family size on sale. State source rules verified independently.
structure Selling where
 seller : Transfer
 issuer : Coupon.Issuer
 interest : Alt.Bond
 only103InterestUnenteredAndOtherFactsVerified : Bool
 deriving Repr,ToJson,FromJson
def interestOnReturn (x : Selling) : Transfer :=
 let k:=x.seller.income
 let p:=k.base
 let a:=p.california.adjustments
 let a:={a with otherStateMunicipalInterest:=if x.interest.caOrLocalCA then 0 else x.interest.interest}
 let p:={p with household:={p.household with taxExemptInterest:=x.interest.interest},
                 california:={p.california with adjustments:=a}}
 {x.seller with income:={k with base:=p,otherFederalAMTI:=k.otherFederalAMTI+Alt.preference57 x.interest}}
def listing (x : Selling) : RealLaw.Sale := ⟨.single,x.seller.residence⟩
def actualEvent (x : Selling) (v : Consequence) : Event :=
 ⟨x.seller.loan,x.seller.residence.sold,false,false,v.sale.federal.gain,v.recaptureMAGI⟩
def beforeGain (x : Selling) (v : Consequence) : Magnitudes :=
 ⟨v.owner.federal.line.agi,x.interest.interest,v.sale.federal.recognized,x.seller.loan.qualifyingIndexed⟩
def Receipt143 (x : Selling) (v : Consequence) : Prop :=
 ProtectedLaw.directDebt (x.issuer,x.interest)=some x.interest.interest ∧
 RealLaw.exclusion false (listing x)=some (RealLaw.counts v.sale.federal) ∧
 RealLaw.exclusion true (listing x)=some (RealLaw.counts v.sale.california) ∧
 income143 (beforeGain x v)=((v.recaptureMAGI:Int),v.percentIncome) ∧
 subsidizedTax (actualEvent x v)=some v.recapture8828 ∧
 v.owner.netTax=v.owner.federal.line.netTax+v.owner.california.netTax
instance (x : Selling) (v : Consequence) : Decidable (Receipt143 x v) := by unfold Receipt143;infer_instance
def withInterest (x : Selling) : Except String Consequence := do
 let p:=x.seller.income.base
 if !x.only103InterestUnenteredAndOtherFactsVerified || !Alt.validBond x.interest ||
    Coupon.place x.issuer != some (if x.interest.caOrLocalCA then .california else .otherState) ||
    p.household.taxExemptInterest != 0 || p.california.adjustments.otherStateMunicipalInterest != 0 then
   throw "Check mortgage statement, private activity preference, issue and income allocation"
 let c ← homeSale (interestOnReturn x)
 if Receipt143 x c then return c
 else throw "Reconcile both gains, final AGI, interest and Form 8828"
theorem debt_and_disposition (x : Selling) (v : Consequence) (t : withInterest x=.ok v) :
 Receipt143 x v := by
 unfold withInterest at t
 obtain ⟨_,t⟩:=ProtectedLaw.acceptOnly t
 obtain ⟨w,_,t⟩:=ExclusionLaw.successfulStep t
 split at t
 · cases Except.ok.inj t;assumption
 · contradiction
def couponIncome (amount : Nat) (repaid? : Option Date := none) : Selling :=
 ⟨sale 0 repaid?,.subdivision .california,
   {Alt.airport 2020 true with interest:=amount,uses:=Alt.selectExample false},true⟩
def mortgageNet (x : Selling) := (withInterest x).toOption.map fun t =>
 (t.sale.federal.recognized,t.recaptureMAGI,t.percentIncome,t.percentPeriod,t.recapture8828,
   t.owner.federal.line.netTax,t.owner.california.netTax,t.owner.netTax)
end TaxLaw.FinancingLaw
