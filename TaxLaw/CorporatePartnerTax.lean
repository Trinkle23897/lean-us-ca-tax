import TaxLaw.OwnAccountInCalifornia
namespace TaxLaw.ConstructionLaw
open Lean
open EnterpriseLaw (Firm CompanyResult CorrectAmounts)
structure AllocatedShare where
  terms : Invested
  nonUnitaryInterestSeparatelySourcedByPartnershipVerified : Bool
  /-- Includes the factor ledger attributable under §23101.
      The distributive share is the sole additional current item. -/
  beforeShare : Firm
  deriving Repr,ToJson,FromJson
def eligibleSource (x : AllocatedShare) :=
  let c:=x.beforeShare.company
  x.terms.yearBegins==2025 && x.nonUnitaryInterestSeparatelySourcedByPartnershipVerified &&
  !c.state.bankOrFinancial && !c.state.activities.commerciallyDomiciledHere &&
  !c.state.activities.incorporatedHere && c.nonbusinessHere==0 && c.state.solicitation.isNone &&
  (match c.state.apportionment with | .allElsewhere => true | _ => false)
/-- Separately allocated, fully taxable federally. Do not run the
    share through the partner's Schedule R a second time. -/
def includeShare (x : AllocatedShare) (amountHere : Nat) : Firm :=
 let f:=x.beforeShare
 let c:=f.company
 let other:=c.nonbusinessElsewhere + (x.terms.amount:Int)-amountHere
 {f with company:={c with nonbusinessHere:=c.nonbusinessHere+amountHere,nonbusinessElsewhere:=other}}
structure PaidOnShare where
  excludedUnder23040_1 : Bool
  attributedToCA : Nat
  corporation : CompanyResult
  deriving Repr,ToJson
def filePartner (x : AllocatedShare) : Except String PaidOnShare := do
 if !eligibleSource x then throw "Review nexus, treatment as nonunitary, federal character and where the partnership sourced this interest."
 let some entry := excludeGain x.terms | throw "Review asset and income totals, underlying fund and the normal source rule."
 let result ← EnterpriseLaw.corporation (includeShare x entry.2)
 return ⟨entry.1,entry.2,result⟩
def IndependentAllocation (x : AllocatedShare) (r : PaidOnShare) :=
  let t:=r.corporation.tax
  let c:=x.beforeShare.company
  eligibleSource x ∧ CorrectAmounts (includeShare x r.attributedToCA) r.corporation ∧
    excludeGain x.terms=some (r.excludedUnder23040_1,r.attributedToCA) ∧
    (r.excludedUnder23040_1=true ↔ NoSource x.terms) ∧
    r.attributedToCA=(if r.excludedUnder23040_1 then 0 else x.terms.amount) ∧
    t.federal.beforeLoss+t.caTaxDeductibleFederally =
        c.operatingProfit+c.federalAdjustment+c.nonbusinessHere+c.nonbusinessElsewhere+x.terms.amount
theorem federal_counts_once (x : AllocatedShare) (v : PaidOnShare) (h : filePartner x=.ok v) :
    IndependentAllocation x v := by
  cases scope:eligibleSource x <;>simp [filePartner,scope] at h
  · cases h
  cases a:excludeGain x.terms <;>simp [a] at h
  rename_i p
  cases b:EnterpriseLaw.corporation (includeShare x p.2) <;>
    simp only [b] at h <;>try contradiction
  rename_i t
  cases h
  have terms:=(capital_and_income ..).mp a
  have f := EnterpriseLaw.tax_from_both_books _ _ ((EnterpriseLaw.company_iff ..).mp b)
  refine ⟨scope,f,a,by grind,by grind,?_⟩
  simp only [CorrectAmounts,includeShare] at f
  grind

def oneInterest (income : Nat) : AllocatedShare :=
  let f:=EnterpriseLaw.outsider 0
  let c:=f.company
  let a:={c.state.activities with qualifiedHere:=true}
  let corp:={c with operatingProfit:=0,nonbusinessHere:=0,state:={c.state with activities:=a}}
  -- The distribution is a separately allocated $65k item. The
  -- independently established 23101(d) factors are in cents.
  let part := EnterpriseLaw.Row.mk 2 .partnership 65 100
      ⟨10000000,10000000⟩ ⟨800000,800000⟩ ⟨0,0⟩
  ⟨ninOne income,true,{f with company:=corp,registration:=.continuing,ledger23101:=[EnterpriseLaw.own a,part]}⟩
end TaxLaw.ConstructionLaw
