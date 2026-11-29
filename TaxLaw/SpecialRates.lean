import TaxLaw.LocalRate
namespace TaxLaw.LevyAuthority
open SourceReading Procedure Merchants Lean
def renew2271 (contract levyBefore finalAffirmed : Bool) := contract && levyBefore && !finalAffirmed
def enoughVotes (yes total : Nat) := total>0 && yes≤total && 3*yes≥2*total
def approvedPurpose (voted specified completed sunsetReached : Bool) (voterMax : Nat) :=
 if voted && specified && !completed && !sunsetReached then voterMax else 0
theorem expires_on_completion (v s d : Bool) (n : Nat) : approvedPurpose v s true d n=0 := by
 simp [approvedPurpose]
structure Emergency where
 year : Nat
 qualifyingUnmet : Bool
 yes : Nat
 members : Nat
 alreadyFixed : Bool
 atMaximum : Nat
 controllerResolutionHearing : Bool
 inadequate : Bool
 agencyCostNoAlternatives : Bool
 beyondControl : Bool
 publicDanger : Bool
 authorizedPortion : Nat
 independentPermittedCents : Option Nat
 deriving Repr,ToJson,FromJson
def controllerGrant (e : Emergency) :=
 e.controllerResolutionHearing && e.inadequate && e.agencyCostNoAlternatives &&
   e.beyondControl && e.publicDanger
structure EmergencyResult where
 oneYear : Nat
 initialHundredthsCent : Nat
 moreCents : Nat
 amountIfSeparatelyAuthorizedCents : Option Nat
 deriving Repr,DecidableEq,ToJson
def emergencyRelief (e : Emergency) : EmergencyResult :=
 let init := e.qualifyingUnmet && enoughVotes e.yes e.members
 let hundredths := if init then e.atMaximum else 0
 let extra := if init && controllerGrant e then e.authorizedPortion else 0
 let due := if hundredths%100=0 then
   constitutionalBound e.independentPermittedCents (hundredths/100+extra) else none
 ⟨e.year+(if e.alreadyFixed then 1 else 0),hundredths,extra,due⟩
theorem no_authority_no_charge (e : Emergency) (h : e.independentPermittedCents=none) :
 (emergencyRelief e).amountIfSeparatelyAuthorizedCents=none := by
 simp [emergencyRelief,h,constitutionalBound]
theorem no_extra_inside_control (e : Emergency) (h : e.beyondControl=false) :
 (emergencyRelief e).moreCents=0 := by simp [emergencyRelief,controllerGrant,h]
def adjustedMillionths (prior : Nat) (popLivingPpm valuePpm : Int) :=
 ((prior:Int) * (1000000 + max popLivingPpm valuePpm)).toNat
def extraContract (ended replacement noBase : Bool) (lastRate amt base : Nat) :
 Nat × Nat :=
 if ended then (if replacement then lastRate else 0,0)
 else (0, if noBase then amt else amt-base)
theorem termination (b : Bool) (r c d : Nat) : extraContract true false b r c d=(0,0) := rfl
def beyond : Article "CA:2270" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool =>
    let (approvedDebt,eligibleNote,refundListed,retirement,charterFund,mayDefer) := q
    approvedDebt || eligibleNote || refundListed || retirement || (charterFund && !mayDefer))⟩
def mandateLevy : Article "CA:2271" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (mandatory,unfunded,auditErr,failedReduce) := q
    (mandatory && unfunded,auditErr,auditErr && failedReduce))⟩
def recurring : Article "CA:2271.1" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (contract,levyBefore,finalAffirmed) := q
    renew2271 contract levyBefore finalAffirmed)⟩
def labor : Article "CA:2271.15" :=
  ⟨onFacts (fun q : Date × Bool × Bool × Bool =>
    let (levied,flsa1974,recurring,changedAfterLevyOrDuty) := q
    levied.stamp<19760101 && flsa1974 && recurring && changedAfterLevyOrDuty)⟩
def controllerAdvice : Article "CA:2271.2" :=
  ⟨CivicProperty.institution "Issue and revise advisory guidelines under Section 2271."⟩
def obligatoryPurpose : Article "CA:2272" :=
  ⟨onFacts (fun q : String × Bool × Bool =>
    let (streets,government43240,utilitiesArticle) := q
    ["5302.5","6467","6468","8809","10206"].contains streets || government43240 || utilitiesArticle)⟩
def historicCost : Article "CA:2273" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Nat × Nat × Nat × Int × Int =>
    let (qualified,terminated,qualifyingNew,noOldBudget,lastRate,actual,old,populationLiving,adjustedValueGrowth) := q
    if qualified then some (extraContract terminated qualifyingNew noOldBudget lastRate (actual*1000000) (adjustedMillionths old populationLiving adjustedValueGrowth)) else none)⟩
def anticipated : Article "CA:2273.1" :=
  ⟨onFacts (fun q : Date × Date × Bool × Bool =>
    let (signed,action,substantialDesign,acquired) := q
    after signed && action.stamp<19730101 && (substantialDesign || acquired))⟩
def publicLease : Article "CA:2273.2" :=
  ⟨onFacts (fun q : Bool × Bool × Date × Bool × Nat × Nat =>
    let (publicPayee,requiredLevy,entered,replaces,oldReduction,newPayment) := q
    publicPayee && requiredLevy && (entered.stamp<19730101 || after entered && replaces && oldReduction≥newPayment))⟩
def emergency : Article "CA:2274" :=
  ⟨onFacts emergencyRelief⟩
def disasterNote : Article "CA:2275" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (statutory,damage,eligibleCharges) := q
    if statutory && damage then eligibleCharges else 0)⟩
def incorrectRateDebt : Article "CA:2276" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (error2267,operatingSameFY,debt) := q
    if error2267 && operatingSameFY then debt else 0)⟩
def rateElection : Article "CA:2277" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (under2285,actual) := q
    if under2285 then actual else 0)⟩
def organizationCharges : Article "CA:2278" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (condition2295,actual) := q
    if condition2295 then actual else 0)⟩
def interest54902 : Article "CA:2279.1" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (govBorrowed,interest,redemption) := q
    if govBorrowed then interest+redemption else 0)⟩
def lighting : Article "CA:2280" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat =>
    let (existed1976,solePurpose,oldLightsCostNow,costAtAdjustedBase) := q
    if existed1976 && solePurpose then oldLightsCostNow - costAtAdjustedBase else 0)⟩
def specificPurpose : Article "CA:2280.01" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Nat =>
    let (authorized,specified,accomplished,expired,limit) := q
    approvedPurpose authorized specified accomplished expired limit)⟩
def municipality : Article "CA:2280.1" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (isCity,compliance43073) := q
    isCity && compliance43073)⟩
end TaxLaw.LevyAuthority
