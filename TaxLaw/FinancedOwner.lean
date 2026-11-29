import TaxLaw.CreditCapacity
namespace TaxLaw.FinancingLaw
open Lean
open Incentives
-- Full year, every unit of one subsidized new CA building
-- tenant/rent qualified, no increase in basis or other federal
-- allocation. Separate conditional CTCAC state authorization.
structure CorporationProject where
 finance : Funded
 stateAward : AwardInfo
 profitBeforeStateIncomeTax : Nat
 federalRateBps : Nat
 certifiedUSAnnualMaximum : Nat
 oneSubsidizedNewBuildingAndFractionsOneAllYear : Bool
 confirmed2025OrdinaryCCorpBothBasesAwardsAndAnalyses : Bool
 stateQualifiedAndAwardAuthorizedIfFederalWholeBasis : Bool
 noOtherFederalAllocationOrStateRoute : Bool
 deriving Repr,ToJson,FromJson
def caProject (x : CorporationProject) : LocalProject := ⟨x.finance,true,false,false,true⟩
def givenWhole (x : CorporationProject) (all : Bool) : AwardInfo :=
 {x.stateAward with allowedAndQualifiedHere:=all}
def qualifyingUS (x : CorporationProject) (basis : Nat) :=
 min x.certifiedUSAnnualMaximum (DRD.ratio x.federalRateBps 10000 basis)
def companyScope (x : CorporationProject) :=
 x.finance.firstTaxYearBeginningForService==2025 && x.finance.yearForSection42eRehab?.isNone &&
 x.finance.sources.all (fun k=>k.issueYear==2025) && total146 x.finance>0 &&
 x.stateAward.inCreditYear==1 && x.stateAward.allowedAndQualifiedHere &&
 (match x.stateAward.category with
  | .ordinarySubsidizedOrAtRisk .. | .additionalSubsidized => true
  | _ => false) &&
 x.profitBeforeStateIncomeTax≤10000000 && 400≤x.federalRateBps && x.federalRateBps≤10000 &&
 x.oneSubsidizedNewBuildingAndFractionsOneAllYear && x.confirmed2025OrdinaryCCorpBothBasesAwardsAndAnalyses &&
 x.stateQualifiedAndAwardAuthorizedIfFederalWholeBasis && x.noOtherFederalAllocationOrStateRoute
structure Sponsor where
 wholeAllocationException : Bool
 eligibleWithoutAllocation : Nat
 taxes : Applied
 deriving Repr,ToJson
def BothCredits (x : CorporationProject) (v : Sponsor) : Prop :=
 let y:=v.taxes
 let c:=y.company
 companyScope x ∧ waiveAllocation x.finance=some (v.wholeAllocationException,v.eligibleWithoutAllocation) ∧
 localAccess false (caProject x)=some v.wholeAllocationException ∧
 localGenerated false (givenWhole x v.wholeAllocationException)=some y.requestedCA ∧
 y.requestedUS=qualifyingUS x v.eligibleWithoutAllocation ∧
 y.usedUS≤y.requestedUS ∧ y.usedCA+y.surplusCA=y.requestedCA ∧
 c.caTaxDeductibleFederally=c.california.tax.toNat ∧
 c.federal.beforeLoss+c.caTaxDeductibleFederally=x.profitBeforeStateIncomeTax ∧
 c.netTax=c.california.tax+c.federal.netTax
instance (x : CorporationProject) (v : Sponsor) : Decidable (BothCredits x v) := by
 unfold BothCredits;infer_instance
def fromProject (x : CorporationProject) : Except String Sponsor := do
 let some (all,basis):=waiveAllocation x.finance | throw "Reconcile aggregate, eligible and traced tax-exempt financing"
 let some ca:=localGenerated false (givenWhole x all) | throw "Check the state reservation, rates and cap"
 let y ← oneCompany "23610.5" x.profitBeforeStateIncomeTax x.profitBeforeStateIncomeTax (qualifyingUS x basis) ca
 return ⟨all,basis,y⟩
def companyProject (x : CorporationProject) : Except String Sponsor := do
 if !companyScope x then throw "Check service year, tenant and rent restrictions, no other allocation or owner limits, California reservation and current deduction"
 let y ← fromProject x
 if BothCredits x y then return y else throw "Reconcile the allocation routes and both credit and taxable income calculations"
theorem qualified_and_claimed (x : CorporationProject) (v : Sponsor) (h : companyProject x=.ok v) :
 BothCredits x v := by
 unfold companyProject at h
 obtain ⟨_,k⟩:=ProtectedLaw.acceptOnly h
 obtain ⟨y,_,e⟩:=ExclusionLaw.successfulStep k
 split at e <;>try contradiction
 cases Except.ok.inj e; assumption
def housingOwner (total : Nat) : CorporationProject :=
 ⟨halfFinanced total,⟨.ordinarySubsidizedOrAtRisk 400 400 400,1,40000,1000000,true⟩,
 1000000,400,40000,true,true,true,true⟩
def afterStateCredit (total : Nat) :=
 (companyProject (housingOwner total)).toOption.map fun s=>
 (s.wholeAllocationException,s.eligibleWithoutAllocation,s.taxes.usedUS,s.taxes.usedCA,
 s.taxes.company.federal.netTax,s.taxes.company.california.tax,s.taxes.company.netTax)
end TaxLaw.FinancingLaw
