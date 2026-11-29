import TaxLaw.TaxReimbursement
namespace TaxLaw.LevyAuthority
open SourceReading Procedure Merchants Lean
/- Local statutory ceilings, subject to constitutional and other overriding limits.
   Inputs for historical comparison must be restated in comparable rate units. -/
def ratio (n d : Nat) : Option (Nat × Nat) := if d=0 then none else some (n,d)
def baseYears (later : Bool) (first second : Nat) := if later then second else first
def prescribed (specific : Option Nat) (fallback excess added : Nat) :=
 (if let some n := specific then n+excess else fallback) + added
def generalCity (floorRate a b added : Nat) (later : Bool) :=
 (if a < floorRate ∧ b < floorRate then floorRate else baseYears later a b) + added
theorem city_both_below (f a b : Nat) (z : Bool) (h : a < f ∧ b < f) :
 generalCity f a b 0 z=f := by simp [generalCity,h]
def consent (qualifying : Bool) (signed entire : Nat) :=
 qualifying && entire>0 && signed≤entire && signed*5≥entire*3
theorem minority_fails (q : Bool) (s e : Nat) (h : 2*s ≤ e) :
 consent q s e=false := by unfold consent; grind
def extra2266 (prior atOldRate : Nat) (population livingPpm : Int) :=
 ((prior:Int)*(1000000+population+livingPpm) - (atOldRate:Int)*1000000).toNat
theorem no_growth_no_extra (n m : Nat) (h : n ≤ m) : extra2266 n m 0 0 = 0 := by
 unfold extra2266
 omega
def constitutionalBound (authority : Option Nat) (requested : Nat) : Option Nat :=
 authority.bind fun cap => if requested ≤ cap then some requested else none
theorem independent_limit (r cap out : Nat) (h : constitutionalBound (some cap) r=some out) :
 out ≤ cap := by simp [constitutionalBound] at h; omega
def outsideLimit : Article "CA:2260" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool × Bool =>
    let (coveredDebt,noteInterestSource,refundOrListed,pensionApproved,charterFund,charterBenefit,superintendent) := q
    coveredDebt || noteInterestSource || refundOrListed || pensionApproved || charterFund || charterBenefit || superintendent)⟩
def adjust135 : Article "CA:2260.5" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (ratiosDiffer,presentationDiffers) := q
    ratiosDiffer || presentationDiffers)⟩
def countyBase : Article "CA:2261" :=
  ⟨onFacts (fun q : Bool × List Nat × List Nat =>
    let (later,first,second) := q
    baseYears later first.sum second.sum)⟩
def fireDistrict : Article "CA:2261.1" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat × Nat =>
    let (historic,providedByLevy,established,receivable,assessed) := q
    if historic && !providedByLevy then some (ratio receivable assessed,established) else none)⟩
def auditTransfer : Article "CA:2261.2" :=
  ⟨onFacts (fun q : Bool × Nat × Nat × Nat × Nat =>
    let (qualifies,year,begins,priorService,nextValue) := q
    if qualifies && year>begins then ratio priorService nextValue else none)⟩
def cityBase : Article "CA:2262" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat × Nat × Option Nat × Nat × Nat =>
    let (charter,later,first,second,oneDollarRestated,ceiling,excess,voter) := q
    if charter then prescribed ceiling (baseYears later first second) excess voter else generalCity oneDollarRestated first second voter later)⟩
def successor : Article "CA:2262.2" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat =>
    let (newByCity,sameServiceAndArea,formerStops,oldRate) := q
    if newByCity && sameServiceAndArea && formerStops then oldRate else 0)⟩
def oldDistrict : Article "CA:2263" :=
  ⟨onFacts (fun q : Date × Option Nat × Nat × Nat × Nat =>
    let (formed,statutory,electedBase,excess,voted) := q
    if formed.stamp<19720101 then some (prescribed statutory electedBase excess voted) else none)⟩
def unable : Article "CA:2263.1" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (transitional,failsBase,resolution,separatelyElected) := q
    if transitional && failsBase && resolution then some (if separatelyElected then "supervisors" else "formation commission hearing") else none)⟩
def newDistrict : Article "CA:2263.2" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat =>
    let (byVoters,maintenanceConsent,signed,total) := q
    byVoters || consent maintenanceConsent signed total)⟩
def harbor : Article "CA:2263.4" :=
  ⟨onFacts (fun q : Nat × Nat × Nat =>
    let (year,selected,additional) := q
    max (if year≥1981 then 75 else 300) selected + additional)⟩
def intercounty : Article "CA:2264" :=
  ⟨onFacts (fun q : Option Nat × Nat × Nat × Nat × Nat =>
    let (enablingPpm,receivable,taxable,homeowner,inventory) := q
    if let some r := enablingPpm then some (r,1000000) else ratio receivable (taxable+homeowner+inventory))⟩
def replaceByVote : Article "CA:2265" :=
  ⟨onFacts (fun q : Option Nat × Nat =>
    let (articleSixApproved,otherRate) := q
    articleSixApproved.getD otherRate)⟩
def alternativeGrowth : Article "CA:2266" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat × Int × Int =>
    let (oldRatePpm,priorRevenue,currentAtOld,securedBase,population,livingPpm) := q
    ratio (oldRatePpm*securedBase+extra2266 priorRevenue currentAtOld population livingPpm) securedBase)⟩
def nonCashSystem : Article "CA:2266.1" :=
  ⟨onFacts (fun q : Bool × Nat × Nat × Nat =>
    let (nonCash,oldRate,current,historic) := q
    if nonCash then ratio (oldRate*current) historic else none)⟩
def timberDistribution : Article "CA:2266.2" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (otherRevenue,priorTimber) := q
    otherRevenue+priorTimber)⟩
def charterTransfer : Article "CA:2266.5" :=
  ⟨onFacts (fun q : Bool × Nat × Nat × Nat =>
    let (firstYearCounty,priorRate,utilityFactorN,utilityFactorD) := q
    if firstYearCounty then ratio (priorRate*utilityFactorN) utilityFactorD else none)⟩
def baseError : Article "CA:2267" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (wrong,year,correctRate) := q
    if wrong && (year==1971 || year==1972) then some correctRate else none)⟩
end TaxLaw.LevyAuthority
