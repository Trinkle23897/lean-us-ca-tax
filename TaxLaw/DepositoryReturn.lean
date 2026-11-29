import TaxLaw.FranchiseInterest
import TaxLaw.ExamplesOfCompanies
import TaxLaw.JoinedIssuerRules
namespace TaxLaw.BondLaw
open Lean
open EnterpriseLaw
-- Ordinary bank doing all business here. As in stable, $100,000
-- net ordinary profit *after* otherwise allowable interest but
-- before this coupon and the state tax. No direct tracing, other
-- obligation, §264, §163(j), ACE, group or loss adjustment. The
-- deposit cost and average balances are for the full tax year.
structure Depository where
 bond : Alt.Bond
 designated : Bool
 exemptAnticipatedAfterAggregationIncludingThis : Nat
 nonAutomaticDesignatedIncludingThis : Nat
 annualAverageBondBasis : Nat
 annualAverageAllBasis : Nat
 depositInterestAlreadyExpensed : Nat
 stipulatedSingleLocalCBankNewIssueAtParNoOtherAdjustments : Bool
 deriving Repr,FromJson,ToJson
def bankBond (x : Depository) : Designation :=
 ⟨x.bond.current,Alt.exempt103 x.bond,Alt.isPrivate x.bond.uses,false,x.designated,
   x.exemptAnticipatedAfterAggregationIncludingThis,x.nonAutomaticDesignatedIncludingThis,
   false,x.bond.uses.proceeds,none⟩
def bankPortfolio (x : Depository) : Funding :=
 let h:=if Alt.exempt103 x.bond then x.annualAverageBondBasis else 0
 let d:=x.annualAverageAllBasis
 let b:=bankEligible (bankBond x)
 ⟨⟨true,true,true⟩,true,⟨d,if b then 0 else h,0,d,if b then h else 0⟩,
 ⟨0,x.depositInterestAlreadyExpensed,0,0⟩,none⟩
def taxableCoupon (x : Depository) := if Alt.exempt103 x.bond then 0 else x.bond.interest
def sumRatios (r : Fractions) :=
 let n:=r.denied265.1*r.denied291.2 + r.denied291.1*r.denied265.2
 let d:=r.denied265.2*r.denied291.2
 (n+d/2)/d
def banking (x : Depository) (r : Fractions) : Firm :=
 let f:=stable ⟨.bank,false⟩
 {f with company:={f.company with
   federalAdjustment:=taxableCoupon x + sumRatios r,
   stateAdjustmentBeforeSourcing:=x.bond.interest}}
def localBank (x : Depository) :=
 let b:=x.bond
 x.stipulatedSingleLocalCBankNewIssueAtParNoOtherAdjustments &&
 b.stateLocalDebt && b.current.valid2025 && b.original.isNone && b.refunded.isNone &&
 !b.strips && !Alt.isPrivate b.uses && b.uses.proceeds>0 &&
 x.annualAverageBondBasis≤b.uses.proceeds && x.annualAverageBondBasis≤x.annualAverageAllBasis &&
 (!Alt.exempt103 b || x.exemptAnticipatedAfterAggregationIncludingThis≥b.uses.proceeds) &&
 (!x.designated || x.nonAutomaticDesignatedIncludingThis≥b.uses.proceeds) &&
 b.interest+x.depositInterestAlreadyExpensed<10000000
structure BankTaxes where
 issueEligible : Bool
 federalDenial : Fractions
 interestAddedLine4 : Nat
 bothTaxes : CompanyResult
 deriving Repr,ToJson
def bankReturn (x : Depository) : Except String BankTaxes := do
 if !localBank x then throw "Review bank status, assets, 2025 ordinary public bond and allocated costs"
 let some r:=bankExpense (bankPortfolio x) | throw "Review average balances"
 let v←corporation (banking x r)
 if !v.attributed.doingUnder23101 || v.tax.caBeforeLoss != (100000+x.bond.interest:Int) then
   throw "State filing is outside the franchise example"
 return ⟨bankEligible (bankBond x),r,x.bond.interest-taxableCoupon x,v⟩
def branchBank (anticipated : Nat) : Depository :=
 let b:Alt.Bond:={Alt.airport 2025 true with
   current:=⟨2025,1,8⟩,interest:=7200,
   uses:={Alt.selectExample false with privateUse:=0,paymentOrSecurity:=0,proceeds:=1000000}}
 ⟨b,true,anticipated,1000000,120000,1000000,50000,true⟩
def booksWithBonds (x : Depository) :=
 (bankReturn x).toOption.map fun v=>
 (v.issueEligible,sumRatios v.federalDenial,v.interestAddedLine4,v.bothTaxes.tax.federal.netTax,
   v.bothTaxes.tax.california.tax,v.bothTaxes.tax.netTax)
end TaxLaw.BondLaw
