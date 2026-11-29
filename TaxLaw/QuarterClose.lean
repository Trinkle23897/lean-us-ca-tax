import TaxLaw.IssuingState
namespace TaxLaw.ProtectedLaw
open Lean
open Mutual
structure OneAsset where
 securityWithReadyQuotations : Bool
 majorityOwnedSubsidiary : Bool
 investmentCompanyUnder1940Act : Bool
 directorsOrTrusteesGoodFaith : Bool
 fairValue : Nat
 market : Nat
 asset : Nat
 deriving Repr,ToJson,FromJson
def atClose (x : OneAsset) :=
 if x.securityWithReadyQuotations && !x.majorityOwnedSubsidiary then some x.market
 else if !x.directorsOrTrusteesGoodFaith ||
   (x.majorityOwnedSubsidiary && x.investmentCompanyUnder1940Act && max x.market x.asset<x.fairValue)
   then none else some x.fairValue
theorem market_or_board (x : OneAsset) (v : Nat) :
 atClose x=some v ↔
 if x.securityWithReadyQuotations ∧ ¬x.majorityOwnedSubsidiary then v=x.market else
 x.directorsOrTrusteesGoodFaith ∧ v=x.fairValue ∧
 (x.majorityOwnedSubsidiary → x.investmentCompanyUnder1940Act → (v≤x.market ∨ v≤x.asset)) := by
 simp [atClose];grind
-- Cohort is one company, or one recognized series, viewed in
-- one jurisdiction. Aggregate includes any qualifying §855 dividends.
structure Declaration where
 regulatedCompany851 : Bool
 portfolioOnly : Bool
 segregated : Bool
 classHoldsBeneficialInterestAndIsPreferredForPortfolio : Bool
 writtenToShareholders : Bool
 capitalGainDividend : Bool
 yearStart : Nat
 items : Mutual.Filing
 deriving Repr,ToJson,FromJson
def letter (x : Declaration) :=
 x.yearStart≥20101223 && x.regulatedCompany851 &&
 (!x.portfolioOnly || (x.segregated && x.classHoldsBeneficialInterestAndIsPreferredForPortfolio)) &&
 x.writtenToShareholders && !x.capitalGainDividend && coherent x.items
def HoldsHalf (x : Mutual.Filing) : Prop :=
 (∀ q∈x.quarters, q.assets≤2*q.exemptObligations) ∨
 (∀ q∈x.quarters, q.assets≤2*q.otherRIC)
theorem one_route_all_year (x : Mutual.Filing) :
 Mutual.eligible x=true ↔ HoldsHalf x := by simp [Mutual.eligible,HoldsHalf]
theorem no_overallocation (x : Mutual.Filing) :
 excess x≤denominator x := by
 cases h : x.reportedPostDecember <;> simp [denominator,usePost,h,excess];grind
-- Exact exempt dividend is the numerator divided by the
-- denominator. Another component gives the single-dollar filing amount.
structure Divided where
 numerator : Nat
 denom : Nat
 asReportedInWholeUnits : Nat
 deriving Repr,ToJson,DecidableEq
def adjustExcess (x : Mutual.Filing) := excess x>0 && !(usePost x && !x.paidPostDecember)
def singleDistribution (x : Declaration) : Option Divided :=
 let z:=x.items
 if !letter x then none else if !Mutual.eligible z then some ⟨0,1,0⟩
 else if !adjustExcess z then some ⟨z.individualReported,1,z.individualReported⟩
 else some ⟨z.individualReported*(denominator z-excess z),denominator z,corrected z⟩
def Allocation852 (x : Declaration) (v : Divided) : Prop :=
 let z:=x.items
 letter x ∧ v.asReportedInWholeUnits=corrected z ∧ v.denom>0 ∧
 (¬HoldsHalf z → v.numerator=0 ∧ v.denom=1) ∧
 (HoldsHalf z → adjustExcess z=false → v.numerator=z.individualReported ∧ v.denom=1) ∧
 (HoldsHalf z → adjustExcess z → v.denom=denominator z ∧
    v.numerator+z.individualReported*excess z=z.individualReported*v.denom)
theorem pro_rata (x : Declaration) (v : Divided) :
 singleDistribution x=some v ↔ Allocation852 x v := by
 have le:=no_overallocation x.items
 have eqn:=congrArg (fun d=>x.items.individualReported*d) (Nat.sub_add_cancel le)
 rw [Nat.mul_add] at eqn
 have ok:=one_route_all_year x.items
 cases v
 simp only [singleDistribution,Allocation852]
 cases a : letter x <;> cases h : Mutual.eligible x.items <;> cases p : adjustExcess x.items <;>
    simp [adjustExcess] at p <;> simp [corrected,h] <;> grind
end TaxLaw.ProtectedLaw
