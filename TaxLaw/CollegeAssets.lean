import TaxLaw.ExemptionEvidence
import TaxLaw.UnrelatedIncome
namespace TaxLaw.CivicProperty
open SourceReading Procedure Merchants Lean
/-- One otherwise exempt nontrust educational corporation.
    All unrelated income is the bookstore's and gross denotes IRC gross
    income. This is a ceiling and does not appraise the property. -/
structure Bookstore where
  annual : TaxExempt.ExemptReturn
  grossBookstoreIncome : Nat
  bookstorePropertyValue : Nat
  bookstoreUseAndSoleAttributionVerified : Bool
  deriving Repr,ToJson,FromJson
def allowed (ubti gross value proposed : Nat) := proposed*gross ≤ value*ubti
def maximumDollars (ubti gross value : Nat) := value*ubti/gross
theorem exact_whole_dollars (u g v p : Nat) (h : 0<g) :
  p≤maximumDollars u g v ↔ allowed u g v p := Nat.le_div_iff_mul_le h
structure BookBill where
  incomeTax : TaxExempt.ExemptBill
  numerator : Nat
  denominator : Nat
  maximumWholeDollarsTaxableByRatio : Nat
  deriving Repr,DecidableEq,ToJson
def incomeAndCeiling (s : Bookstore) : Except String BookBill := do
 let t ← TaxExempt.bill s.annual
 let u := t.federal.taxable
 let g := s.grossBookstoreIncome
 if !s.bookstoreUseAndSoleAttributionVerified || s.annual.ordinaryTrust || g==0 ||
    t.federal.gross>g || u>g then
    throw "Review fiscal period, exception, unrelated activity and expenses, the institution's return and denominator."
 return ⟨t,u,g,maximumDollars u g s.bookstorePropertyValue⟩
def oneStore (related : Bool) : Bookstore :=
 let job : TaxExempt.Business := ⟨.ordinary related,true,30000,9000⟩
 let t : TaxExempt.ExemptReturn := ⟨false,false,[.trade job],0,true,true⟩
 ⟨t,100000,1500000,true⟩
def newRelief (reflectedInContract paid : Bool) (reduction : Nat) :=
 let credit := if reflectedInContract then 0 else reduction
 if paid then (0,credit) else (credit,0)
theorem no_double_lease_benefit (already paid : Bool) (cents : Nat) :
 let s := newRelief already paid cents
 s.1+s.2≤cents ∧ (s.1=0 ∨ s.2=0) := by
 cases already <;> cases paid <;> simp [newRelief]
def institution (s : String) := ParcelClaims.ifInScope s
def population (q : Nat × Bool × Bool × Bool × Bool) :=
 let (residents,thirdClassCountyCharterCity,soleOwnedNonprofit,onlyPublic,insideCity) := q
 let deemed := residents>750000 && thirdClassCountyCharterCity && soleOwnedNonprofit && onlyPublic
 (deemed,deemed && insideCity)
theorem boundary (a b c d : Bool) : (population (750000,a,b,c,d)).1 = false := by simp [population]
def presumption : Article "CA:201" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (here,federalExempt,stateExempt) := q
    here && !federalExempt && !stateExempt)⟩
def deemedTransit : Article "CA:201.1" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (transitSoleNonprofit,nonpublicPossession,withinArea) := q
    (transitSoleNonprofit,transitSoleNonprofit && nonpublicPossession,
     transitSoleNonprofit && withinArea && !nonpublicPossession))⟩
def fair : Article "CA:201.2" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (nonprofitContract25905to25908,countyOwned,usedInFair,profitOrConcessionaire) := q
    nonprofitContract25905to25908 && countyOwned && usedInFair && !profitOrConcessionaire)⟩
def charter : Article "CA:201.3" :=
  ⟨onFacts population⟩
def convention : Article "CA:201.4" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (palmSpringsSoleNonprofit,feeTitleLeasedToCity,onlyConventionOrRelatedPublic,insideCity) := q
    palmSpringsSoleNonprofit && feeTitleLeasedToCity && onlyConventionOrRelatedPublic && insideCity)⟩
def topUp : Article "CA:201.5" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat =>
    let (determination,paid,hypotheticalOwnerTax,fullValueTax) := q
    if determination<hypotheticalOwnerTax then fullValueTax-paid else 0)⟩
def port : Article "CA:201.6" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (onlyPublic,nonprofitIrrevocablyDedicatedVentura,withinDistrict,profitOrConcessionaire) := q
    onlyPublic && nonprofitIrrevocablyDedicatedVentura && withinDistrict && !profitOrConcessionaire)⟩
def parks : Article "CA:201.7" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (qualifyingNonprofitAgreement,stateOwned,parkUse) := q
    (qualifyingNonprofitAgreement,qualifyingNonprofitAgreement && stateOwned && parkUse))⟩
def publicBookstore : Article "CA:202" :=
  ⟨onFacts incomeAndCeiling⟩
def collegeBookstore : Article "CA:203" :=
  ⟨onFacts incomeAndCeiling⟩
def publicLease : Article "CA:202.2" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (reflected,paid,reduction) := q
    newRelief reflected paid reduction)⟩
def worshipLeaseTwelfths : Article "CA:206.2" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat =>
    let (reflected,paid,reduction,wholeOrPartialMonths) := q
    newRelief reflected paid (reduction * min 12 wholeOrPartialMonths))⟩
def publicCollege : Article "CA:202.5" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (personalSolelyED89000,collegeItself,auxiliaryOrStudentUnderDirectorAgreement) := q
    personalSolelyED89000 && (collegeItself || auxiliaryOrStudentUnderDirectorAgreement))⟩
def pupils : Article "CA:202.6" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (authorizedStudentOrg,personalOnlyStatutoryActivities) := q
    authorizedStudentOrg && personalOnlyStatutoryActivities)⟩
def ucPersonal : Article "CA:202.7" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (personalOwnedOrUsed,ucStudentGovernment,ucAffiliatedNonprofitBookstore) := q
    personalOwnedOrUsed && (ucStudentGovernment || ucAffiliatedNonprofitBookstore))⟩
def attribution : Article "CA:203.1" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (personalOwnedOrUsed,affiliatedNonprofitBookstore) := q
    personalOwnedOrUsed && affiliatedNonprofitBookstore)⟩
def specialCollege : Article "CA:203.5" :=
  ⟨institution "Named institutional property including successors and qualifying Huntington trust property has article XIII §4(c) exemption."⟩
end TaxLaw.CivicProperty
