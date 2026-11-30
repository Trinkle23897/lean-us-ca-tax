import TaxLaw.DistrictShift
namespace TaxLaw.Allot
open SourceReading Procedure Merchants Lean
def debtChino : Article "CA:97.23" :=
  ⟨direct (fun q : Bool × Nat × Nat => q.1)
    (fun (_chinoCoveredBondsNotFullyAmortized,stream,service) =>
       (min stream service,stream-service,"Reimburse excess to auditor for education fund"))⟩
def fireRelief : Article "CA:97.31" :=
  ⟨direct (fun q : Nat × Bool × Nat × Nat =>
     q.1 < 350000 && q.2.1 && q.2.2.2 > 0 && q.2.2.1 ≤ q.2.2.2)
   (fun (_census1990,_fireProgramReportedEligible1993,thisB2F,allB2F) =>
      -- Cap at the smaller of half the local shortfall and its share
      -- of the $2 million statewide ceiling (§97.31(b)(4),(5)).
      let (n,d) := if allB2F < 4000000 then (thisB2F,2)
                   else (thisB2F*2000000,allB2F)
      (n,d,"Carry adjustment to later annual allocations"))⟩
def publicSafety : Article "CA:97.313" :=
  ⟨direct (fun q : Nat × Bool × Nat × Nat => q.1==1995 && q.2.1)
     (fun (_, _qualifiedBoardDirected,noLimit,actual) => (min 1550000 (noLimit-actual),
        "From education fund to public safety only. Carry forward except where displaced."))⟩
def berkeley : Article "CA:97.33" :=
  ⟨direct (fun q : Nat × Bool × Nat × Nat => q.1==1993 && q.2.1)
    (fun (_, _namedCityOrCounty,shiftNeeded,certifiedFireLoss) => shiftNeeded-certifiedFireLoss)⟩
def alternative (fy firstYear qualifyingSchoolIncrease countyShift : Nat) :=
  if firstYear ≥ 1994 && firstYear == fy then min qualifyingSchoolIncrease countyShift else 0
def teeter : Article "CA:97.36" :=
  ⟨onFacts (fun z : Nat × Nat × Nat × Nat => alternative z.1 z.2.1 z.2.2.1 z.2.2.2)⟩
def residualBenefit : Article "CA:97.361" :=
  ⟨direct (fun laterYear : Bool => laterYear) (fun _ => "No carryover of unused §97.36 reduction")⟩
theorem no_later (y d n cap : Nat) (after : d < y) : alternative y d n cap = 0 := by
  simp [alternative,Nat.ne_of_lt after]
def library : Article "CA:97.37" :=
  ⟨onFacts (fun s : Nat × Bool × Bool × Bool =>
    let (fy,freeOrIndependentReducingForOther,school19116,requiredERAF) := s
    fy ≥ 1994 && freeOrIndependentReducingForOther && !school19116 && !requiredERAF)⟩
def excessFunds : Article "CA:97.38" :=
  ⟨direct (fun q : String × Nat × Bool × Nat × Nat × Nat =>
     let (county,y,allEntireCollegesExcess,_,_,total) := q
     ((county == "Marin" && y≥1993) || (county=="Mono" && y≥1994)) && allEntireCollegesExcess && total>0)
    (fun (_,_,_,remainingAfterPriorities,agencyReduction,total) => (remainingAfterPriorities*agencyReduction,total))⟩
def altFire : Article "CA:97.39" :=
  ⟨direct (fun namedClaraFireERAFAndYear : Bool × Nat => namedClaraFireERAFAndYear.1 && namedClaraFireERAFAndYear.2 ≤ 1996)
     (fun _ => "Deemed correct. No §97.2 or §97.3 fund correction for calculation error.")⟩
def countyMethod : Article "CA:97.4" :=
  ⟨direct (fun q : Nat × Bool × Nat => q.1 ≥ 1992 && q.2.1)
      (fun q => (q.2.2,"Deposit as if no redevelopment reduction. Only education. Countywide method optional."))⟩
def redevelopment : Article "CA:97.401" :=
  ⟨direct (fun dateAndDeposit : Date × Nat => decide (dateAndDeposit.1.stamp ≥ 20120201))
       (fun q => ("Use prescribed former agency trust fund deposits for §97.4",q.2))⟩
def police : Article "CA:97.41" :=
  ⟨direct (fun yEligibleAnd92fund : Nat × Bool × Nat => yEligibleAnd92fund.1≥1995 && yEligibleAnd92fund.2.1)
    (fun q => (min 3 (q.1-1994)*q.2.2,3))⟩
def sanLuis : Article "CA:97.44" :=
  ⟨direct (fun q : Nat × Bool × Nat × Nat => q.1 ≥ 1995 && q.2.1)
    (fun (_,_,fromERAF3750,toERAF3750) => (fromERAF3750 : Int)-toERAF3750)⟩
def countyEducation (conditional : Bool) :=
  direct (fun q : Bool × Bool × Nat × Nat × Nat => q.1 && (!conditional || q.2.1) &&
      185185*(q.2.2.2.1+q.2.2.2.2) ≤ 100000*q.2.2.1)
    (fun (_deposit33681_9,_sb1045,total,offices,colleges) =>
      (185185*offices,185185*colleges,100000*total-185185*(offices+colleges),100000))
def conditionSB : Article "CA:97.45" := ⟨countyEducation true⟩
def remainder : Article "CA:97.46" := ⟨countyEducation false⟩
end TaxLaw.Allot
