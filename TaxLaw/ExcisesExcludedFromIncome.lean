import TaxLaw.BusinessStartAndDisposal
import TaxLaw.TaxDeduction
namespace TaxLaw.CompanyGroupLaw
open Lean
open SALT (Tax275 denied)
deriving instance ToJson,FromJson,Repr for Tax275

def excluded (x : Nat × Tax275) := denied x.1 x.2

def retainedPortion (m : Nat) : Tax275 → Nat
    | .federalIncomeIncludingPayroll a => min m a
    | .federalProfits | .transferTaxes | .realAllocatedToOther => 0
    | .foreignOrPossessionIncome b => if b then 0 else m
    | .outsideList => m
    | .chapter k => if k∈["37","41","42","43","44","45","46","50A","54"] then 0 else m

/-- Classify taxes after §164(d),(f) allocation. Retention here is
    subject to further restrictions such as §164(c). -/
theorem disallowed_and_retained (x : Nat × Tax275) (v : Nat) :
    some (excluded x)=some v ↔ v + retainedPortion x.1 x.2=x.1 := by
    rcases x with ⟨a,w⟩
    cases w <;> simp [excluded,denied,retainedPortion] <;> grind

def blockedExcise (buy : Bool) (n : Nat) :=
   let ch := if buy then "37" else "50A"
   let (k,s) := if buy then (Change.buyback,"4501") else (.drugAssessment,"5000D")
   (excluded (n,.chapter ch),if stateModification k (2025,s) then n else 0)

theorem no_excise_reduces_income (buy : Bool) (n : Nat) : blockedExcise buy n=(n,n) := by
    cases buy <;> simp [blockedExcise,stateModification,excluded,denied]

/-- Statutory periods for a particular designated drug. Facts are
    the boundaries established under (b),(c); represent each civil
    day once even if two periods overlap. -/
structure PriceDay where
   noAgreementPeriod : Bool
   noPricePeriod : Bool
   renegotiationPeriod : Bool
   certifiedInformationPeriod : Bool
   terminationSuspension : Bool
   deriving Repr,ToJson,FromJson

def counted (d : PriceDay) :=
    !d.terminationSuspension && (d.noAgreementPeriod || d.noPricePeriod ||
      d.renegotiationPeriod || d.certifiedInformationPeriod)

structure PriceSale where
   negotiationEligibleListed : Bool
   madeOrEnteredInStatutoryUS : Bool
   manufacturerProducerOrImporterSale : Bool
   /-- Prior days for this drug and effective day, after any order
       changing the sale date under (f)(2). -/
   earlier : List PriceDay
   today : PriceDay
   excludedSaleAfterCrossReferences : Bool
   netPrice : Nat
   deriving Repr,ToJson,FromJson

structure PriceCharge where
    ordinal : Nat
    rateOnPricePlusTax : Nat
    taxNumerator : Nat
    denominator : Nat
    deriving DecidableEq,Repr,ToJson

def dayIndex (x : PriceSale) := (x.earlier.filter counted).length+1
def effectiveRate (x : PriceSale) := SpecialExcise.share (dayIndex x)

def designatedSale (x : PriceSale) : Option PriceCharge :=
   if x.excludedSaleAfterCrossReferences || !x.negotiationEligibleListed ||
    !x.madeOrEnteredInStatutoryUS || !x.manufacturerProducerOrImporterSale || !counted x.today
     then none else
   let p := effectiveRate x
   some ⟨dayIndex x,p,x.netPrice*p,100-p⟩

def noncompliantSale (x : PriceSale) :=
    x.negotiationEligibleListed ∧ x.madeOrEnteredInStatutoryUS ∧ x.manufacturerProducerOrImporterSale ∧
      (x.today.noAgreementPeriod ∨ x.today.noPricePeriod ∨ x.today.renegotiationPeriod ∨
       x.today.certifiedInformationPeriod) ∧ ¬x.today.terminationSuspension ∧ ¬x.excludedSaleAfterCrossReferences

theorem designated_sales_only (x : PriceSale) (v : Option PriceCharge) :
    some (designatedSale x)=some v ↔
    (v=none ∧ ¬noncompliantSale x) ∨
    (noncompliantSale x ∧ v=some ⟨dayIndex x,effectiveRate x,x.netPrice*effectiveRate x,100-effectiveRate x⟩) := by
    simp [designatedSale,noncompliantSale,counted];grind

theorem designated_price_and_both_books (x : PriceSale) (v : PriceCharge)
    (h : designatedSale x=some v) :
    0<v.denominator ∧ 100*v.taxNumerator=v.rateOnPricePlusTax*(v.taxNumerator+v.denominator*x.netPrice) ∧
    blockedExcise false v.taxNumerator=(v.taxNumerator,v.taxNumerator) := by
   obtain ⟨bad,_⟩ | ⟨_,yes⟩ := (designated_sales_only x (some v)).mp (congrArg some h)
   · cases bad
   · have e := Option.some.inj yes
     subst v
     have rate := SpecialExcise.inclusive_rate (dayIndex x) x.netPrice
     exact ⟨rate.1,rate.2,no_excise_reduces_income ..⟩

def overlapSale (suspendedToday : Bool) : PriceSale :=
   let d : PriceDay := ⟨true,true,false,false,false⟩
   ⟨true,true,true,[d,{d with terminationSuspension:=true}],
     {d with terminationSuspension:=suspendedToday},false,3500⟩
end TaxLaw.CompanyGroupLaw
