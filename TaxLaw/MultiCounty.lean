import TaxLaw.PowerAllocation
namespace TaxLaw.Allot
open SourceReading Procedure Merchants Lean
structure Unitary where
  fiscal : Nat
  subjectToGeneralCWithExclusions : Bool
  eligibleRevenue : Nat
  priorNonDebtShare : Nat
  priorNonDebtTotal : Nat
  priorQualifyingSecuredLeviesHere : Nat
  priorQualifyingSecuredLeviesCounty : Nat
def weight (q : Unitary) :=
  let gain := 100*q.eligibleRevenue - 102*q.priorNonDebtTotal
  if gain == 0 then (q.eligibleRevenue*q.priorNonDebtShare,q.priorNonDebtTotal)
  else (102*q.priorNonDebtShare*q.priorQualifyingSecuredLeviesCounty + gain*q.priorQualifyingSecuredLeviesHere,
        100*q.priorQualifyingSecuredLeviesCounty)
def unitaryShare : Article "CA:100" :=
  ⟨direct (fun p : Unitary => p.fiscal ≥ 1988 && p.subjectToGeneralCWithExclusions &&
    p.priorNonDebtTotal > 0 && p.priorQualifyingSecuredLeviesCounty > 0) weight⟩
def interests : Article "CA:100.01" :=
  ⟨direct (fun q : Nat × Bool => q.1 ≥ 1995 && q.2)
    (fun _ => "County §401.8 rights separate countywide rate area. Apply §100(b) sum, (c) and (d) allocations.")⟩
def qualifiedRail : Article "CA:100.11" :=
  ⟨direct (fun q : Nat × Bool × Date × Nat =>
      let (fy,boeRegulatedRailBuildingLoadingOrTransload,completedAndServed,originalWithLandWithoutTrack) := q
      fy ≥ 2007 && boeRegulatedRailBuildingLoadingOrTransload && completedAndServed.stamp > 20070101 &&
        originalWithLandWithoutTrack ≥ 100000000)
     (fun q => (q.2.2.2,5,"Allocate this value exclusively to situs areas. Remainder separately by county, adjusting for changed mileage."))⟩
def currentFactor : Article "CA:100.2" :=
  ⟨direct (fun yearAndSupplemental75 : Nat × Bool => yearAndSupplemental75.1 ≥ 1985 && yearAndSupplemental75.2)
     (fun q => q.1)⟩
def protection : Article "CA:100.4" :=
  ⟨direct (fun classYearSupplemental75 : Nat × Nat × Bool => classYearSupplemental75.1==18 &&
     classYearSupplemental75.2.1 ≤ 1999 && classYearSupplemental75.2.2) (fun _ => Basis.deemed)⟩
def priorCruz : Article "CA:100.3" :=
  ⟨direct (fun santaCruzAndFiscal : Bool × Nat => santaCruzAndFiscal.1 && santaCruzAndFiscal.2==1993)
    (fun _ => "Supplemental Allocation Fund. Board allocates to enterprise districts or County Library Fund.")⟩
def renewCruz : Article "CA:100.3" :=
  ⟨direct (fun santaCruzYearActiveAgreement : Bool × Nat × Bool =>
      santaCruzYearActiveAgreement.1 && santaCruzYearActiveAgreement.2.1 ≥ 1997)
    (fun q => if q.2.2 then "Supplemental Allocation Fund for enterprise districts or CSA 11"
               else "Retain or restore enterprise district allocation")⟩
def river : Article "CA:100.6" :=
  ⟨direct (fun v : Bool × Nat × Nat => v.1 && v.2.1 ≥ 1992 && v.2.1 != 1993)
    (fun (_qualifyingSacramento,_,priorUnderCAndE) => priorUnderCAndE)⟩
def victor : Article "CA:100.7" :=
  ⟨direct (fun projectAndFYCounterfactual : Bool × Nat × Nat =>
    projectAndFYCounterfactual.1 && projectAndFYCounterfactual.2.1 ≥ 1999)
   (fun (_,y,using1997Base) => (using1997Base,"Pro rata debit to other project jurisdictions",
     if y+1 ≥ 2004 && (y+1-2004)%5==0 then some (California.Date.mk (y+1) 6 30) else none))⟩
def suspended : Article "CA:100.05" :=
  ⟨direct (fun fy : Nat => fy == 2009) (fun _ => "Suspend Cal. Constitution XIII §25.5(a)(1)(A)")⟩
def oneALoan : Article "CA:100.06" :=
  ⟨direct (fun yearSubjectPriorAndApprovedHardship : Nat × Bool × Nat × Nat =>
     yearSubjectPriorAndApprovedHardship.1==2009 && yearSubjectPriorAndApprovedHardship.2.1)
     (fun (_,_,prior,relief) => (8*prior-100*relief,200,
       "Two equal transfers to Supplemental Revenue Augmentation Fund, Jan 15 and May 3 2010, before agreed reallocations."))⟩
end TaxLaw.Allot
