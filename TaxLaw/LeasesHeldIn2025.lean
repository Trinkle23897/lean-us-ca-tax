import TaxLaw.PoolAfterFormer
namespace TaxLaw.BarrierLaw
open Lean
open Passive
/-- MFJ, two 42-year-old U.S. citizens, CA residents all year,
    wages of one spouse and separately tested long-term domestic
    rentals. All current and released amounts qualify as ordinary QBI
    (including the origination years). No other carry, recharacterized
    item, PTP, disposition, rental aggregation election, personal use,
    dealer rents, SE earnings, dependents or additional items.
    Standard deductions. See Form 8582 I, II, 3801 and §199A. -/
structure Landlords where
 wages : Nat
 first : Profession
 spouse : Profession
 sites : List Place
 receiptsForCAExclusion : Nat
 separateRealPropertyTradesAndFourLedgers : Bool
 ordinaryPost2017QBIOnly : Bool
 otherHouseholdAndWageFacts : Bool
 deriving Repr,FromJson,ToJson
def realtyPro (x : Landlords) := professional false true x.first x.spouse
def eachRent (ca alt : Bool) (x : Landlords) (p : Place) : RentalYear :=
 let y:=page ca alt p
 ⟨p.key,y.basisAndRisk,y.oldPassive,realtyPro x,participates p.efforts,
   isActive p && (y.oldPassive == 0 || y.allOldYearsActive)⟩
def post2017 (p : Place) :=
 let u:=p.customerUse
 0<u.den && rental u && p.lowestOwnershipIncludingSpouse≤10000 &&
 p.efforts.managementMinutes≤combined p.efforts && !p.efforts.specialFarming2032A &&
 p.placedYear≥2018 && p.placedYear≤2025 &&
 !p.passThroughAcquisitionYear.any (fun n=>n<2018 || n>2025) &&
 [p.us,p.usAlt,p.ca,p.caAlt].all (fun b=>
   b.basisAndRisk.riskTestApplies && (limit b.basisAndRisk).includeNowAndDeductNext==0 &&
   (b.oldPassive==0 || !isActive p || b.allOldYearsActive))
def continuingTrades (x : Landlords) :=
 x.separateRealPropertyTradesAndFourLedgers && x.ordinaryPost2017QBIOnly && x.otherHouseholdAndWageFacts &&
 x.wages≥40000 && x.wages≤250000 && validProfession x.first && validProfession x.spouse &&
 !x.sites.isEmpty && (x.sites.map Place.key).eraseDups.length==x.sites.length &&
 (x.sites.map (fun p=>p.efforts.minutes)).sum≤x.first.allServiceMinutes &&
 (x.sites.map (fun p=>p.efforts.spouse)).sum≤x.spouse.allServiceMinutes &&
 x.sites.all post2017
-- 8582 line 6. Ignore the aggregate passive loss and each rental
-- real estate loss becoming nonpassive under 469(c)(7). Retain net
-- taxable income after local 469(f) use, and net passive gains.
def beforeAllowance (x : Landlords) (alt : Bool) :=
 let rows:=x.sites.map fun p=> rentalLine false (eachRent false alt x p)
 let gains:=(rows.map fun r=>r.nonpassive.toNat).sum
 let passive:=(rows.map fun r=>r.pool.profitOrLossAfterPrior).sum
 x.wages+gains+passive.toNat
def toPool (x : Landlords) (ca alt : Bool) : Portfolio :=
 ⟨.ordinary,beforeAllowance x alt,x.sites.map (eachRent ca alt x)⟩
theorem each_state (x : Landlords) (p : Place) (alt : Bool) :
 (rentalLine true (eachRent true alt x p)).stillPassive ∧
 ((rentalLine false (eachRent false alt x p)).stillPassive=false ↔
    (meets x.first ∨ meets x.spouse) ∧ participates p.efforts) ∧
 (toPool x false alt).modifiedFederal=(toPool x true alt).modifiedFederal := by
 simp [toPool,eachRent,realtyPro,professional,rentalLine,isPassive];grind
def leaseSample (minutes wages : Nat) : Landlords :=
 let b:Book:=⟨normal 24000,6000,true⟩
 let a:={samplePlace (normal 24000) with efforts:=work minutes 0,us:=b,ca:=b,usAlt:=b,caAlt:=b}
 let c:={samplePlace (normal (-19000)) with key:=2,efforts:=work 1500 0}
 ⟨wages,⟨minutes+1500,minutes,0,0⟩,⟨112000,0,0,0⟩,[a,c],140000,true,true,true⟩
end TaxLaw.BarrierLaw
