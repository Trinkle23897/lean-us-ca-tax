import TaxLaw.LicenseRecovery
namespace TaxLaw.LicenseFees
open SourceReading Procedure Merchants Lean
def chpBalance (allocation certifiedBalance : Nat) :=
 (min allocation certifiedBalance,allocation-certifiedBalance,certifiedBalance-allocation)
theorem city_carry_exact (allocated claim : Nat) :
 (chpBalance allocated claim).1+(chpBalance allocated claim).2.2=claim := by
 dsimp [chpBalance];omega
def cityPct (elapsedMonths : Nat) := 150-10*min 5 (elapsedMonths/12)
theorem city_year_six (n : Nat) (h : n≥60) : cityPct n = 100 := by
 unfold cityPct; omega
structure IncorporatedCity where
 formed : Date
 appliedAfter1990 : Bool
 amendmentsApply : Bool
 fromUnincorporated : Bool
 elapsedFullFiscalYears : Nat
 elapsedMonths : Nat
 votersAtIncorporation : Nat
 actual : Nat
 additionalAnnexation : Nat
def populationHundredths (x : IncorporatedCity) : Option Nat :=
 if !x.amendmentsApply || !x.formed.valid || x.formed.stamp == 20040805 then none
 else some (100*x.additionalAnnexation +
  if x.formed.stamp>20040805 && x.fromUnincorporated then cityPct x.elapsedMonths*x.actual
  else if x.formed.year≥1987 && x.formed.stamp<20040805 &&
     x.elapsedFullFiscalYears<(if x.appliedAfter1990 then 7 else 10)
    then 100*max x.actual (3*x.votersAtIncorporation) else 100*x.actual)
def localFundBasis (d : Date) :=
 if d.stamp≥20040701 then 7490
 else if 20030701≤d.stamp && d.stamp≤20040229 then 2807
 else if 19910801≤d.stamp && d.stamp<19920801 then 2572 else 2433
def mobileHistoric (sold request : Date) (daysDelinquent : Nat)
 (countyVerifiedCurrent verifiedNotOnRollPrior19841001 paidDelinquentAndPenalty
  salesTaxIfRequired : Bool) :=
 sold.valid && request.valid && sold.stamp≤19800630 && daysDelinquent≥120 &&
 request.stamp≤19861231 && salesTaxIfRequired &&
 (if verifiedNotOnRollPrior19841001 then paidDelinquentAndPenalty else countyVerifiedCurrent)
def nevada_10752_5 : Article "CA:10752.5" :=
  ⟨onFacts (fun q : Bool × Date × Bool =>
    let (additionalEnactmentNevadaOrdinance,d,financeNotice) := q
    additionalEnactmentNevadaOrdinance && d.stamp<(if financeNotice then 20130701 else 20110701))⟩
def nevada_10752_7 : Article "CA:10752.7" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (localOrdinanceNevada,dedicatedLocalLawEnforcement2011) := q
    localOrdinanceNevada && dedicatedLocalLawEnforcement2011)⟩
def irp_10754_1 : Article "CA:10754.1" :=
  ⟨onFacts (fun q : Bool × Date × Nat =>
    let (subjectIRP,due,fee) := q
    if subjectIRP && due.year==1998 then some (1999,feeRound fee 4) else none)⟩
def gap_10754_11 : Article "CA:10754.11" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat × Nat =>
    let (untransferredQualifyingOffsets,requiredTransfers,previouslyAppropriated,localShortfall,localPrior) := q
    (untransferredQualifyingOffsets+requiredTransfers-previouslyAppropriated,localShortfall-localPrior))⟩
def oldMobile_10760 : Article "CA:10760" :=
  ⟨onFacts (fun q : Date × Date × Nat × Bool × Bool × Bool × Bool =>
    let (sale,application,lateDays,verifiedCurrent,verifiedNotOnRoll,paidDelinquent,salesTaxIfRequired) := q
    mobileHistoric sale application lateDays verifiedCurrent verifiedNotOnRoll paidDelinquent salesTaxIfRequired)⟩
def coach_10766 : Article "CA:10766" :=
  ⟨onFacts (fun underVehicleCode : Bool => underVehicleCode)⟩
def applies_10767 : Article "CA:10767" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (coach,articleOverrides) := q
    coach && !articleOverrides)⟩
def excepted_10768 : Article "CA:10768" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (coach,n) := q
    coach && [10853,10854,10855,10856].contains n)⟩
def late_10769 : Article "CA:10769" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (coachHere,feeDue,paid) := q
    coachHere && feeDue && !paid)⟩
def coachPenalty_10770 : Article "CA:10770" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat × Date × Nat =>
    let (lateOriginalOver20,lateYearRoundOrAnnual,vlf,otherTwoFees,day,thenEffectiveBP) := q
    if lateYearRoundOrAnnual then feeRound (vlf+otherTwoFees) 5
    else if lateOriginalOver20 then feeRound (vlf*(if day.year<1978 then thenEffectiveBP else 2000)) 10000 else 0)⟩
def penaltyAllocation_11001 : Article "CA:11001" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat × Nat =>
    let (penalty,license,registrationAndWeight,fallbackLicense,fallbackTotal) := q
    if license+registrationAndWeight>0 then some (penalty*license,license+registrationAndWeight) else if fallbackTotal>0 then some (penalty*fallbackLicense,fallbackTotal) else none)⟩
def localFund_11001_5 : Article "CA:11001.5" :=
  ⟨onFacts (fun q : Date × Nat × Nat =>
    let (d,regular,complianceExcessBase) := q
    (regular*localFundBasis d,10000,if d.stamp≥20040701 then (complianceExcessBase-14000000,2) else (0,1)))⟩
def statutoryAppropriation_11002 : Article "CA:11002" :=
  ⟨onFacts (fun chapterPurpose : Bool => chapterPurpose)⟩
def coachGeneral_11003_1 : Article "CA:11003.1" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (trailer10751,collected) := q
    if trailer10751 then collected else 0)⟩
def agencyCost_11003 : Article "CA:11003" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (startFY,legislature) := q
    if startFY==2011 then 25000000 else legislature)⟩
def bonds_11004 : Article "CA:11004" :=
  ⟨onFacts (fun q : Nat × Nat × Nat =>
    let (januaryInterest,julyInterest,julyRedemption) := q
    ((1201,januaryInterest),(601,julyInterest+julyRedemption)))⟩
def deductCHP_11004_5 : Article "CA:11004.5" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (allocation,certified) := q
    chpBalance allocation certified)⟩
def rapid_11005_1 : Article "CA:11005.1" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (cityOwnOrJoint,cityContributesJurisdiction,countyContributesWithin,qualifiedRapidTransit) := q
    qualifiedRapidTransit && (cityOwnOrJoint || cityContributesJurisdiction || countyContributesWithin))⟩
def cityExclusion_11005_2 : Article "CA:11005.2" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (b1,receives97_3,receives56842_2) := q
    b1 && (receives97_3 || receives56842_2))⟩
def localLawEnforcement_11005 : Article "CA:11005" :=
  ⟨onFacts (fun q : Date × Nat × Nat × Nat × Nat =>
    let (d,total,refunds,enforcement,reserve) := q
    if d.stamp≥20110701 then some (total-refunds-enforcement-reserve) else none)⟩
def population_11005_3 : Article "CA:11005.3" :=
  ⟨onFacts populationHundredths⟩
def supplement_11005_4 : Article "CA:11005.4" :=
  ⟨onFacts (fun q : Nat × Bool × Nat × Nat =>
    let (yearStart,isCity,loss,aggregateLoss) := q
    if yearStart==1993 && aggregateLoss>0 && loss≤aggregateLoss then some ((if isCity then 90000000 else 40000000)*loss,aggregateLoss) else none)⟩
def election_11005_5 : Article "CA:11005.5" :=
  ⟨onFacts (fun q : Date × Option Date =>
    let (paid,lastElection) := q
    lastElection.any (fun (d : Date) => d.valid && d.stamp≤paid.stamp && paid.stamp≤(months d 120).stamp))⟩
def estimate_11005_6 : Article "CA:11005.6" :=
  ⟨onFacts (fun q : Nat × Nat × Bool × Date × Nat × Nat =>
    let (current,estimate,certifiedAtFinanceRequest,received,charge,reasonableCost) := q
    (if certifiedAtFinanceRequest && estimate>current then some (following received 1,estimate) else none,min charge reasonableCost))⟩
def commercial_11006 : Article "CA:11006" :=
  ⟨onFacts (fun q : Date × Nat × Nat × Nat × Nat × Nat =>
    let (d,securedFirst,account,growth,securedOthers,balance) := q
    if d.stamp≥20011231 then some [securedFirst,if d.stamp≥20100701 then 0 else account,growth,securedOthers,balance] else none)⟩
end TaxLaw.LicenseFees
