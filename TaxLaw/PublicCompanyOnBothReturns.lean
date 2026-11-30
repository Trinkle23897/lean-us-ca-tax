import TaxLaw.ExcisesExcludedFromIncome
import TaxLaw.ExamplesOfCompanies
import TaxLaw.JoinedIssuerRules
namespace TaxLaw.CompanyGroupLaw
open Lean
open EnterpriseLaw (Firm CompanyResult)
open SpecialExcise (Issuer Repurchase)

/-- A calendar-year domestic, listed C issuer with established
    income tax inputs and one additional potential insider purchase.
    Keep that transaction out of the annual book pending attribution.
    Gross profit and other adjustments exclude both modeled expenses. -/
structure PublicBusiness where
    baseFirm : Firm
    costUS : OrganizingYear
    costCA : OrganizingYear
    considered : AcquiredShares
    purchaseDollars : Nat
    priorBooks : Repurchase
    incidenceAndSeparatePoolsThroughDecember2025Confirmed : Bool
    independentAdjustmentsAndDisjointAnnualValues : Bool
    deriving Repr,ToJson,FromJson

def coveredFirm (b : PublicBusiness) :=
    b.incidenceAndSeparatePoolsThroughDecember2025Confirmed &&
    b.independentAdjustmentsAndDisjointAnnualValues &&
    b.costUS.paidOrIncurred.year≤2025 && b.costCA.paidOrIncurred.year≤2025 &&
    b.costUS.electedTaxYearBegan.year≤2025 && b.costCA.electedTaxYearBegan.year≤2025 &&
    b.priorBooks.domesticEstablishedMarket && !b.priorBooks.fundREITorRIC &&
    b.considered.market==.domestic && !purchasedDirectly b.considered

def includeMember (x : PublicBusiness) (k : LiableForBuyback) : Repurchase :=
    if k=.coveredIssuerAnnualNetting then
        {x.priorBooks with specifiedAffiliateFromOutsiders :=
            x.priorBooks.specifiedAffiliateFromOutsiders+x.purchaseDollars}
    else x.priorBooks

/-- Whole dollars, nearest with ties up, once after aggregation. -/
def displayedCost : Option ExpenseYear → Nat
    | none => 0
    | some p => (p.yearlyNumerator+p.monthsDenominator/2)/p.monthsDenominator

def booksAfterOpening (b : PublicBusiness) (us ca : Nat) :=
    let f := b.baseFirm
    let c := f.company
    {f with company := {c with federalAdjustment := c.federalAdjustment-us,
                               stateAdjustmentBeforeSourcing := c.stateAdjustmentBeforeSourcing-ca}}

structure PublicReturn where
    organizationalUS : Nat
    organizationalCA : Nat
    attribution : LiableForBuyback
    taxes : Issuer
    deriving Repr,ToJson,DecidableEq

def collectBooks (x : PublicBusiness) : Option (Nat × Nat × LiableForBuyback × Nat) := do
    let a ← createdEntity false x.costUS
    let b ← createdEntity true x.costCA
    let k ← chargeIssuer x.considered
    let n ← taxOnRedemptions (includeMember x k)
    return (displayedCost a,displayedCost b,k,n)

def annualPublicTax (x : PublicBusiness) : Except String PublicReturn :=
    if !coveredFirm x then .error "Resolve statutory issuer status, the income adjustments and both 2025 pools" else
    match collectBooks x with
    | none => .error "Review the expense dates, equity percentages and annual buyback exemptions"
    | some (us,ca,k,_) =>
       match EnterpriseLaw.corporation (booksAfterOpening x us ca) with
       | .error s => .error s
       | .ok z => .ok ⟨us,ca,k,SpecialExcise.addExcise z.tax (includeMember x k)⟩

def accountsReconciled (b : PublicBusiness) (v : PublicReturn) :=
   let f := booksAfterOpening b v.organizationalUS v.organizationalCA
   let n := v.taxes.onePercentUnroundedCents
   let book := includeMember b v.attribution
   coveredFirm b ∧
   (∃ a,createdEntity false b.costUS=some a ∧ v.organizationalUS=displayedCost a) ∧
   (∃ a,createdEntity true b.costCA=some a ∧ v.organizationalCA=displayedCost a) ∧
   chargeIssuer b.considered=some v.attribution ∧
   taxOnRedemptions book=some n ∧ blockedExcise true n=(n,n) ∧
   v.taxes.grossBeforeExceptions=SpecialExcise.grossFMV book ∧
   (∃ z,EnterpriseLaw.BothActs f z ∧ v.taxes.incomeTaxUS=z.tax.federal.netTax ∧
      v.taxes.incomeTaxCA=z.tax.california.tax) ∧
   v.taxes.combinedUnroundedCents=100*(v.taxes.incomeTaxCA+v.taxes.incomeTaxUS)+n

theorem formation_and_repurchases_on_both_returns (x : PublicBusiness) (v : PublicReturn)
     (success : annualPublicTax x=.ok v) : accountsReconciled x v := by
   unfold annualPublicTax at success
   obtain ⟨covered,success⟩ := RetirementLaw.unlessError _ _ _ success
   cases t : collectBooks x with
   | none => simp [t] at success
   | some k =>
     simp only [t] at success
     simp only [collectBooks,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at t
     obtain ⟨a,ha,b,hb,i,hi,n,hn,rfl⟩ := t
     cases c : EnterpriseLaw.corporation (booksAfterOpening x (displayedCost a) (displayedCost b)) with
     | error message => simp [c] at success
     | ok z =>
       simp only [c,Except.ok.injEq] at success
       subst v
       have both := EnterpriseLaw.both_corporate_taxes _ _ c
       have tax := (gross_threshold_then_net ..).mp hn
       have checked : taxOnRedemptions (includeMember x i)=some (SpecialExcise.buybackCents (includeMember x i)) := by
         simp [taxOnRedemptions,tax.1]
       refine ⟨?_,⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,hi,checked,no_excise_reduces_income ..,
               rfl,⟨z,both,rfl,rfl⟩,?_⟩
       · simpa using covered
       · obtain ⟨_,_,_,_,_,_,_,_,_,_,total⟩ := both.1
         simp [SpecialExcise.addExcise,total]

def priorPool (months : Nat) :=
    let p := openedFor 53000 months
    {p with paidOrIncurred:=⟨2024,1,1⟩,electedTaxYearBegan:=⟨2024,1,1⟩,
            monthsBeforeYear:=12,expenditure:={p.expenditure with activeMonths:=24}}

def listedCase (holdingBasisPoints price issued : Nat) : PublicBusiness :=
    ⟨EnterpriseLaw.stable ⟨.operating,false⟩,priorPool 180,priorPool 204,
     buysParent holdingBasisPoints,price,⟨true,false,900000,0,0,0,0,0,issued⟩,true,true⟩
end TaxLaw.CompanyGroupLaw
