import TaxLaw.DeemedFactors
namespace TaxLaw.Allot
open SourceReading Procedure Merchants Lean
def oldNegative : Article "CA:96.11" :=
  ⟨direct (fun validYearAndPriorAndNew : Bool × Nat × Nat × Nat =>
    validYearAndPriorAndNew.1 && validYearAndPriorAndNew.2.1 ≥ 2011)
    (fun (_,fy,p,c) => if fy ≥ 2015 then some 0 else if fy < 2013 then some (min p c) else none)⟩
def merger : Article "CA:96.15" :=
  ⟨direct (fun eligibleSuccessorCityPlusDistrict : Bool × Nat × Nat => eligibleSuccessorCityPlusDistrict.1)
    (fun s => s.2.1+s.2.2)⟩
def rescue : Article "CA:96.16" :=
  ⟨direct (fun orangePlanOrTrusteeAndYear : Bool × Nat => orangePlanOrTrusteeAndYear.1 && orangePlanOrTrusteeAndYear.2 ≥ 1996)
     (fun x => if x.2 == 1996 then "Four million each from flood control and harbor funds to county"
       else if x.2 ≤ 2015 then "Carry adjustment" else "Compute without past adjustment")⟩
structure SecondClass where
  secondClassCounty : Bool
  appellateFinalChapter745Invalid : Option Date
  financeEqualTransferDetermined : Option Date
  fiscal : Nat
  affectsSantaAnaAdversely : Bool
def operative (x : SecondClass) (y : Nat) :=
  let t := (California.Date.mk y 7 1).stamp
  x.appellateFinalChapter745Invalid.any (fun d => d.stamp < t) &&
     !x.financeEqualTransferDetermined.any (fun d => d.stamp < t)
def invalidated : Article "CA:96.165" :=
  ⟨direct (fun x : SecondClass => x.secondClassCounty && !x.affectsSantaAnaAdversely &&
       (operative x x.fiscal || operative x (x.fiscal-1)))
      (fun x => if operative x x.fiscal then "Replace Ch 745 with prescribed 1995–96 adjustments of $4m" else "Recompute without prior adjustments")⟩
def countyLibrary : Article "CA:96.18" :=
  ⟨direct (fun q : Bool × Nat × Nat × Nat =>
    let (sanDiegoEnactment,y,now,prior) := q
    sanDiegoEnactment && 1999 ≤ y && y ≤ 2001 && now ≤ 3000000 && prior+now ≤ 9000000)
     (fun q => (q.2.2.1,"County to free library. Do not reflect shift in increment."))⟩
def suisun : Article "CA:96.21" :=
  ⟨direct (fun solanoYearCurrentAnd1987 : Bool × Nat × Nat × Nat =>
     solanoYearCurrentAnd1987.1 && solanoYearCurrentAnd1987.2.1 ≥ 1987 && solanoYearCurrentAnd1987.2.2.2 > 0)
    (fun (_,y,n,m) => (263000*(if y==1987 then m else n),m,90000,173000,"Use original 1987 reduction shares"))⟩
def zoo : Article "CA:96.22" :=
  ⟨direct (fun yearAndEligible95h2Aid : Nat × Nat => yearAndEligible95h2Aid.1==1988 && yearAndEligible95h2Aid.2>0)
    (fun x => (x.2,5,"Transfer from eligible recreation agency for zoo only. Adjust increment and carry forward."))⟩
def fireDistrict : Article "CA:96.23" :=
  ⟨direct (fun nevadaYearNorthSanJuanIncrement : Bool × Nat × Int =>
       nevadaYearNorthSanJuanIncrement.1 && nevadaYearNorthSanJuanIncrement.2.1 ≥ 1993)
     (fun (_,fy,i) => if fy==1993 then (56684,1,"31783 from general fund, 24901 from others")
                else (256*i,10000,"Carry initial adjustment. Reduce other local agency growth pro rata."))⟩
def health : Article "CA:96.7" :=
  ⟨direct (fun countyTakesOver1939HealthAndAid : Bool × Nat => countyTakesOver1939HealthAndAid.1)
    (fun x => x.2+504957)⟩
def withdraw : Article "CA:96.6" :=
  ⟨direct (fun q : Bool × Bool × Nat × Bool => q.1)
    (fun (_insideProject,stanislaus,fy,otherwiseHigher) =>
      if stanislaus && fy ≥ 2001 && otherwiseHigher then "May withdraw by tax rate area"
      else "Withdraw redevelopment increment only from jurisdictions in project area")⟩
def schools : Article "CA:96.4" :=
  ⟨direct (fun q : Bool × Nat × Nat => q.1)
    (fun (_paidOffUnder33608And33670,eligibleCity,arrearsWith7PctSimple) =>
      let schoolDoubled := min eligibleCity (2*arrearsWith7PctSimple)
      (schoolDoubled,2*eligibleCity-schoolDoubled,2,"Treat as city allocation elsewhere. Actual cost assessable."))⟩
def rollback : Article "CA:96.8" :=
  ⟨direct (fun x : Date × Nat × Nat × Nat =>
    x.1.year ≥ 1982 && x.1.stamp ≤ (California.Date.mk x.1.year 8 1).stamp && x.2.2.2 > 0)
    (fun (_,waiver,securedValue,total) => (waiver*securedValue,total,"Reduce secured bill, no state school backfill. Ignore for allocation."))⟩
end TaxLaw.Allot
