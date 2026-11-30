import TaxLaw.PortionReassessed
import TaxLaw.BaseOnTheFollowingLien
import TaxLaw.ReportingAHomeSale
import TaxLaw.FamilyBasis
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open ReturnsData (Closing ClosedSale legalClosing)
open Disposition (OnDeath deathBasis)

/-- Two equal undivided separate interests inherited outside marriage.
   Seller has independently occupied and owned the entire residence for
   at least 24 months after succession. No prior exclusion, exchange,
   nonqualified use, depreciation, other adjustments, estate valuation
   exception, or special home-sale rule. No itemized deductions. -/
structure InheritedSale where
  ownership : Coresidents
  confirmedEqualTenantsInCommonUnrelatedNoOtherException : Bool
  confirmedOrdinaryInheritanceAndSameBasisBothCodes : Bool
  verifiedFullHomeUseAndSingleResidentWagesOnly : Bool
  supplementalIfChangeNoOtherRevaluationTimelyHomeowner : Bool
  ownIncomeBasis : Nat
  inheritedIncomeMarketAtDeath : Nat
  rollBaseEachBeforeTransfer : Nat
  inheritedRollMarketAtDeath : Nat
  marketWholeAt2025Lien : Nat
  standardLevyOnly : Bool
  sold : Date
  salePrice : Nat
  sellingExpenses : Nat
  wages : Nat
  wholeGainCertificate : Bool
  deriving Repr, ToJson, FromJson

def acquiredShare (q : InheritedSale) : OnDeath :=
  ⟨.inheritedIncludingEstate,q.ownership.death,true,false,.marketOnDeath,
    0,q.inheritedIncomeMarketAtDeath,false,0,0,none,false,none,none⟩

def householdBasis (q : InheritedSale) :=
  q.ownIncomeBasis + deathBasis (acquiredShare q)

theorem inherited_half_only (q : InheritedSale) :
     Disposition.applies1014 (acquiredShare q) ∧
     householdBasis q = q.ownIncomeBasis + q.inheritedIncomeMarketAtDeath := by
  simp [householdBasis,deathBasis,acquiredShare,Disposition.applies1014,Disposition.fromEstate,
    Disposition.cap1014,Disposition.donorAgain,Disposition.usualValue,Disposition.generalValue]

def completeOwnershipMonths (q : InheritedSale) :=
  let d := q.ownership.death
  min 60 ((12*q.sold.year+q.sold.month) - (12*d.year+d.month) -
    (if q.sold.day<d.day then 1 else 0))

def inheritedClosing (q : InheritedSale) : Closing :=
  let months := completeOwnershipMonths q
  let h := {California.Examples.worker with wages := q.wages}
  let i := {Cases.baseline with base := {California.Examples.owner with household:=h}}
  let b : Home.Basis := ⟨householdBasis q,0⟩
  let s : Home.Sale := {
    acquired:=q.ownership.death, sold:=q.sold, acquiredIn1031:=false,
    optedOut:=false, expatriate877:=false, surviving:=none, ownedInWindow:=months,
    head:=⟨months,months,false,0,36,0,.none⟩,spouse:=none,
    periods:=⟨civilDay q.sold-civilDay q.ownership.death,0,0,0,0⟩,
    grossProceeds:=q.salePrice, sellingExpenses:=q.sellingExpenses,
    federal:=b, state:=b }
  -- The transaction concerns a California home and a California resident.
  ⟨i,s,true,q.wholeGainCertificate,false,true⟩

theorem affidavit_preserves_return (q : InheritedSale) (signed : Bool) :
  inheritedClosing {q with ownership:={q.ownership with signedAffidavitUnderPenaltyOfPerjury:=signed}} =
    inheritedClosing q := rfl

structure PropertyAndSale where
  retainedBothCountyBases : Bool
  propertyBaseAtTransfer : Nat
  propertyAssessedJan2025Cents : Nat
  basicAnnualBeforeProrationCents : Nat
  incomeBasis : Nat
  seller2025 : ClosedSale
  deriving Repr, ToJson, DecidableEq

-- Regular annual roll. The output is the basic levy on the whole unit
-- prior to any buyer/seller proration or later supplemental assessment.
def propertyColumns (q : InheritedSale) (sale : ClosedSale) (kept : Bool) : Option PropertyAndSale := do
   let old := q.rollBaseEachBeforeTransfer
   let changed := q.inheritedRollMarketAtDeath
   let newPart := if kept then 102*old else followingYearCents q.ownership.death changed
   let total2024 := 102*old+newPart
   guard (total2024%100==0)
   let a := California.Property.bill ⟨.continuing (total2024/100) 0,q.marketWholeAt2025Lien,
                                       .homeowner,0,0⟩
   return ⟨kept,old + (if kept then old else changed),a.assessedCents,a.basicCents,
            householdBasis q,sale⟩

def estateClear (q : InheritedSale) :=
   q.confirmedEqualTenantsInCommonUnrelatedNoOtherException &&
   q.confirmedOrdinaryInheritanceAndSameBasisBothCodes &&
   q.verifiedFullHomeUseAndSingleResidentWagesOnly && q.standardLevyOnly &&
   q.supplementalIfChangeNoOtherRevaluationTimelyHomeowner &&
   q.ownership.onlyTwoIndividualsJointOrInCommonEntirety &&
   q.ownership.survivorTakesWholeImmediatelyAtDeath && q.ownership.succession  !=  .another &&
   !q.ownership.otherExclusion && q.ownership.death.year==2023 &&
   q.sold.valid2025 && completeOwnershipMonths q≥24 &&
   q.inheritedRollMarketAtDeath>0 && q.salePrice≥600

def deathAndSale (q : InheritedSale) : Option PropertyAndSale := do
   guard (estateClear q)
   let ruling ← resolve (survivingOwner "62.3") q.ownership
   let tax ← (legalClosing (inheritedClosing q)).toOption
   propertyColumns q tax (ruling == .excludeThisTransfer)

def SoldOneHome (q : InheritedSale) (r : PropertyAndSale) :=
   estateClear q ∧ ∃ ruling tax, resolve (survivingOwner "62.3") q.ownership=some ruling ∧
       legalClosing (inheritedClosing q)=.ok tax ∧
       propertyColumns q tax (ruling == .excludeThisTransfer)=some r

theorem shared_home (q : InheritedSale) (r : PropertyAndSale) :
    deathAndSale q=some r ↔ SoldOneHome q r := by
  unfold deathAndSale SoldOneHome
  by_cases h : estateClear q
  · cases a : legalClosing (inheritedClosing q) <;>
      simp [guard,h,Option.bind_eq_some_iff,Except.toOption]
  · simp [guard,h]
    change (none : Option PropertyAndSale) ≠ some r
    simp

def inheritedJune (signed : Bool) : InheritedSale :=
  ⟨oneSurvivor signed,true,true,true,true,150000,400000,155000,400000,850000,true,
    ⟨2025,7,1⟩,900000,30000,100000,false⟩

def yearResults (signed : Bool) :=
 (deathAndSale (inheritedJune signed)).map fun r =>
   (r.propertyBaseAtTransfer,r.propertyAssessedJan2025Cents,r.basicAnnualBeforeProrationCents,
    r.incomeBasis,r.seller2025.recognizedUS,r.seller2025.usTax,r.seller2025.stateTax,r.seller2025.required1099S)

set_option maxHeartbeats 6200000 in
set_option maxRecDepth 50000 in
set_option synthInstance.maxSize 17000 in
theorem home_roll_and_two_returns :
    yearResults true = some (310000,32252400,315524,550000,70000,23955,11565,true) ∧
    yearResults false = some (555000,57742200,570422,550000,70000,23955,11565,true) := by
  decide +kernel
end TaxLaw.RealEstateLaw
