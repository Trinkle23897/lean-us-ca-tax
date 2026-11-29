import TaxLaw.LastEqualized
namespace TaxLaw.CountyEqualization
open SourceReading Procedure Merchants Lean
structure District where
 nonexcludedLocalAgency : Bool
 countyAssessmentsBasedOnRoll : Bool
 resolutionInForce : Bool
 fullTaxableValueDollarsByCounty : List Nat
 intendedRevenueDollars : Nat
 sumAtOrdinaryMaxDollars : Nat
 exceedsIndividualMax : Bool
 deriving ToJson,FromJson,Repr
def entitled (d : District) :=
 d.nonexcludedLocalAgency && d.countyAssessmentsBasedOnRoll && d.resolutionInForce &&
 d.fullTaxableValueDollarsByCounty.length>1
def shares (v : List Nat) (amount : Nat) := v.map (amount*·)
theorem amounts_reconcile (v : List Nat) (amount : Nat) :
 (shares v amount).sum=amount*v.sum := by
 unfold shares
 induction v with
 | nil => simp
 | cons u xs ih => simp [ih,Nat.mul_add]
def exceed (q : District) :=
 entitled q && q.intendedRevenueDollars≤q.sumAtOrdinaryMaxDollars
structure Split where
 fractions : List AssetSitus.Allocated
 individualOverageAllowed : Bool
 proposalWithinCap : Bool
 deriving ToJson,Repr,DecidableEq
def district (x : District) : Except String Split :=
 let v := x.fullTaxableValueDollarsByCounty
 if !entitled x || v.sum==0 then .error "需核对多县地区资格、决议及完整估值" else
 .ok ⟨v.map (fun w => AssetSitus.portion x.intendedRevenueDollars w v.sum),exceed x,
       !x.exceedsIndividualMax || exceed x⟩
def proposed (amount : Nat) : District :=
 ⟨true,true,true,[12000000,18000000],amount,180000,true⟩
def adopt : Article "CA:2131" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (coversMultiple,eligibleAdValoremDistrict,countyDemandsByJan1,directorsAdoptByJan31) := q
    (coversMultiple && eligibleAdValoremDistrict && countyDemandsByJan1,coversMultiple && eligibleAdValoremDistrict && directorsAdoptByJan31))⟩
def requiredAllocation : Article "CA:2132" :=
  ⟨onFacts district⟩
def rateOrCertify : Article "CA:2133" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (adopted,mustSet,ratesRaiseEachShares,immediateTransmission,revenuesBySep1) := q
    adopted && (if mustSet then ratesRaiseEachShares && immediateTransmission else revenuesBySep1))⟩
def aggregateLimit : Article "CA:2134" :=
  ⟨onFacts exceed⟩
end TaxLaw.CountyEqualization
