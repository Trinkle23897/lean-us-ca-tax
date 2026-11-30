import TaxLaw.ExemptionComponents
import TaxLaw.CountyGrants

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open California (Date)

inductive ClaimRegion where
  | alameda | losAngeles | orange | sanDiego | santaBarbara | santaClara | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive LocalShare where
  | location | sameCounty | adjoining | remainder
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Columns A1, B1, C1, D1 of §7204.2(e)(5) in basis points. -/
def localRefundDistribution : ClaimRegion → Nat × Nat × Nat × Nat
  | .alameda => (3691,3349,2563,397)
  | .losAngeles => (3387,5495,802,316)
  | .orange => (2214,2315,3862,1609)
  | .sanDiego => (4826,1615,591,2968)
  | .santaBarbara => (2043,2597,1544,3816)
  | .santaClara => (2831,3533,3343,293)
  | .other => (3004,4522,1350,1124)

def regionShare (region : ClaimRegion) (band : LocalShare) :=
  let (a,b,c,d) := localRefundDistribution region
  match band with | .location=>a | .sameCounty=>b | .adjoining=>c | .remainder=>d

theorem allocation_exhausts_refund (r : ClaimRegion) :
    regionShare r .location + regionShare r .sameCounty +
      regionShare r .adjoining + regionShare r .remainder = 10000 := by cases r <;> decide +kernel

structure FederalContractClaim where
  decisionApplies : Bool
  remittance : Date
  cityReport : Option Date
  countyReport : Option Date
  useCityPlan : Bool
  planThisEntity : Option Nat
  totalLocalDeductions : Nat
  requiredLocalTotal : Nat
  taxPaidBasis : Bool
  useTaxSelfAccrued : Bool
  selfAccruedRefundHere : Nat
  region : ClaimRegion
  band : LocalShare
  oneLocation : Bool
  salesHere : Nat
  salesTotal : Nat
  claimantComputed : Nat
  allRefunds : Nat
  settlement : Nat
  localFactorBP : Nat
  y1 : Nat
  y2 : Nat
  y3 : Nat
  district : Bool
  districtFactorBP : Nat
  districtClaim : Nat
  districtTotal : Nat
  deriving Repr, ToJson, FromJson

namespace FederalContractClaim
def timely (d : Option Date) := d.any (fun a=>a.valid && a.stamp≤19930401)
def usePlan (x : FederalContractClaim) :=
  timely (if x.useCityPlan then x.cityReport else x.countyReport)
def active (x : FederalContractClaim) := x.decisionApplies && x.remittance.valid && 19930701≤x.remittance.stamp
def formula (x : FederalContractClaim) :=
  x.active && !x.district && !x.usePlan && x.taxPaidBasis && !x.useTaxSelfAccrued
def y (x : FederalContractClaim) : LocalShare → Nat
  | .location=>10000 | .sameCounty=>x.y1 | .adjoining=>x.y2 | .remainder=>x.y3
def locationRatio (x : FederalContractClaim) :=
  if x.oneLocation then (1,1) else (x.salesHere,x.salesTotal)
def amount (x : FederalContractClaim) (b : LocalShare) : Option (Nat × Nat) := do
  guard (x.formula && x.claimantComputed≤x.allRefunds && x.allRefunds>0 &&
    x.y b≤10000 && x.localFactorBP≤10000)
  let (n,d) := x.locationRatio
  guard (d>0 && n≤d)
  return (x.settlement*x.claimantComputed*x.localFactorBP*n*regionShare x.region b*x.y b,
    x.allRefunds*d*1000000000000)
def transit (x : FederalContractClaim) : Option (Nat × Nat) := do
  guard (x.active && x.district && x.taxPaidBasis && !x.useTaxSelfAccrued &&
    x.districtClaim≤x.districtTotal && x.districtTotal>0 && x.districtFactorBP≤10000)
  return (x.settlement*x.districtClaim*x.districtFactorBP,x.districtTotal*10000)
def transfer (x : FederalContractClaim) : Option (Nat × Nat) := do
  guard (x.active && (!x.taxPaidBasis || !x.useTaxSelfAccrued))
  if x.district then return ← x.transit
  if x.usePlan then return (← x.planThisEntity,1)
  if x.useTaxSelfAccrued then return (x.selfAccruedRefundHere,1)
  x.amount x.band
def proposed (v : Option (Nat × Nat)) :=
  fractionAtRow v.isSome (v.getD (0,1)) ++ missingEstimate v.isNone "Resolve coverage, plan, allocation totals and legal basis."
def taskForce (x : FederalContractClaim) (isCity : Bool) : List EstimateLine :=
  let report := if isCity then x.cityReport else x.countyReport
  let covered := x.decisionApplies
  [taxLine covered (if isCity then "League of California Cities appoints task force."
      else "California State Association of Counties appoints task force."),
   taxLine covered "Recommend method of distributing the liability.",quarterDate covered ⟨1993,4,1⟩,
   quarterDate (covered && timely report) ⟨1993,7,1⟩,metTest (covered && !timely report)]
def bandSet (x : FederalContractClaim) (single : Bool) : List EstimateLine :=
  let a := x.formula && x.oneLocation==single
  let s := fun b=>fractionAtRow (a && (x.amount b).isSome) ((x.amount b).getD (0,1))
  [metTest a,taxLine a "Begin formula table.",s .location,s .sameCounty,s .adjoining,s .remainder,
   taxLine a "End formula table."]
def rows (x : FederalContractClaim) : List EstimateLine :=
  let t := metTest
  let cur := x.formula
  let band := fun b=>t (x.band==b)
  let r := fun n=>rateAtRow cur n 10000
  let rate := fun b=>r (regionShare x.region b)
  let a := x.region== .alameda || x.region== .losAngeles || x.region== .orange
  let tab := rate .location ++ rate .sameCounty ++ rate .adjoining ++ rate .remainder
  let district := x.active && x.district
  let loc := fractionAtRow (cur && x.allRefunds>0) (x.claimantComputed*x.settlement,x.allRefunds)
  let trans := fractionAtRow (district && x.districtTotal>0) (x.districtClaim*x.settlement,x.districtTotal)
  [taxLine x.decisionApplies "Seek negotiated settlement ending audit costs. Start deductions on or after July 1, 1993."] ++
  x.taskForce true ++ x.taskForce false ++
  [t (x.totalLocalDeductions==x.requiredLocalTotal),t (!x.usePlan),proposed x.transfer] ++
  x.bandSet true ++ x.bandSet false ++
  [t x.taxPaidBasis ++ baseLine x.useTaxSelfAccrued x.selfAccruedRefundHere,t cur,band .location,band .sameCounty,
   band .adjoining,band .remainder,rate .location,rate .sameCounty,rate .adjoining,rate .remainder,
   loc,loc,r x.localFactorBP,r x.y1,r x.y2,r x.y3,t (!x.oneLocation),
   fractionAtRow (cur && !x.oneLocation && x.salesTotal>0) x.locationRatio,
   tab,t a,t (!a),numbers district 7271,proposed x.transit,t district,rateAtRow district x.districtFactorBP 10000,trans,trans]
end FederalContractClaim

def contractorCut (single : Bool) (band : LocalShare) : FederalContractClaim :=
  ⟨true,⟨1993,7,1⟩,none,none,true,none,500000,500000,true,false,0,.alameda,band,single,
   30,60,20000,100000,1000000,5000,5000,5000,5000,false,1250,20000,100000⟩
def wholeContractDollars (x : FederalContractClaim) :=
  x.transfer.bind fun (n,d)=>if n%d==0 then some (n/d) else none

theorem aerospace_contract_shares :
    wholeContractDollars (contractorCut true .location)=some 36910 ∧
    wholeContractDollars (contractorCut false .location)=some 18455 ∧
    wholeContractDollars (contractorCut true .sameCounty)=some 16745 ∧
    wholeContractDollars {contractorCut true .location with district:=true}=some 25000 :=
  by decide +kernel

end TaxLaw.IncomeDeductionsLaw
