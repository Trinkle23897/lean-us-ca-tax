import TaxLaw.ExemptionComponents
import TaxLaw.TaxableMenu

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open ExclusionLaw

def fsa125 : Nat → Option Nat
  | 2025 => some 3300
  | 2026 => some 3400
  | _ => none

def choice125 (y : Nat) (p : ElectiveBenefit) : Option Bool := do
  let limit ← fsa125 y
  return allowedChoice {p with employerPaidHealthFSA:=false} &&
    (!p.employerPaidHealthFSA || p.planMaxSalaryReduction?.any (· ≤ limit))

structure ChoicePlan125 where
  startsIn : Nat
  menu : MenuChoice
  benefit : ElectiveBenefit
  reservist : ReserveAccount
  preferredThroughSpouseOrDependent : Bool
  allRelatedAndPredecessorsAggregated : Bool
  deriving Repr, ToJson, FromJson

def choiceIncome125 (x : ChoicePlan125) :=
  if !x.allRelatedAndPredecessorsAggregated || choice125 x.startsIn x.benefit != some true
    then none else taxableChoice x.menu

def employeeChoiceLines (x : ChoicePlan125) : List EstimateLine :=
  let p := x.menu
  let v := choiceIncome125 x
  let q := v.join
  let (y,a) := q.getD (0,0)
  let r := p.participant
  let high := preferred r
  let (e,c) := safeEqual p.safeguards
  let noCoverage := !coveredMenu p
  let bar := fun b => baseLine (q.isSome && b) a
  let (k,before,life) := match p.deferred with
    | .no => (0,false,false) | .qualifying401kArrangement => (1,false,false)
    | .schoolPostRetirementGroupLife b c => (2,b,c) | .hsa223 => (3,false,false)
    | .otherDeferral => (4,false,false)
  let s := p.safeguards
  let b := x.benefit
  let qualified := metTest (choice125 x.startsIn b == some true)
  let h := x.reservist
  let reserved := reserveProtected h == some true
  let cap := fsa125 x.startsIn
  [taxLine (v==some none) "Choice alone creates no income." ++
      missingEstimate v.isNone "Review year, plan, terms and aggregation.",
   bar (noCoverage && high && unequalBenefits p),bar (high && p.otherwiseFavorsEligibility && !e),
   bar (high && p.favorsQualifiedOrTotalBenefitsOrContributions && !c),
   bar (r.key416i1 && 4*p.qualifiedBenefitsKey>p.qualifiedBenefitsEveryone),numbers q.isSome y,
   metTest (!p.favorsQualifiedOrTotalBenefitsOrContributions || c),
   metTest v.isSome,metTest v.isSome,metTest p.writtenForEmployeeParticipants,metTest p.choiceAtLeastTwoIncludingCashAndQualified,
   taxLine (!(deferralException p.deferred).1) "Disqualifying deferral.",metTest (k==1),
   metTest (k==2 && before && life),metTest before,metTest life,taxLine (k==2 && before && life) "§79 group-term insurance.",
   metTest (k==3),metTest high,metTest high,metTest r.officerOrCoveredRelation,
   metTest (r.wholeShare>0 && 20*r.greatestVoteOrValueOrCoveredRelation>r.wholeShare),metTest r.highlyCompensatedOrCoveredRelation,
   metTest (high && x.preferredThroughSpouseOrDependent),metTest high,
   qualified,qualified,taxLine b.marketedAdvertisedOrOfferedAsLongTermCare "Disqualified.",
   taxUnless b.exchange1301QualifiedHealthPlan b.qualifiedEmployerOfferingGroupMarketOnExchange "Disqualified.",
   metTest (b.exchange1301QualifiedHealthPlan && b.qualifiedEmployerOfferingGroupMarketOnExchange),
   metTest p.collectiveAgreementFoundBySecretary,metTest c,metTest (s.everyCategory.all minimumHealth),
   numbers true (s.everyCategory.filter (fun z => z.includesForEachSimilarlySituated==z.majorityHighlyPaidCoverage)).length,
   numbers true (s.everyCategory.filter (fun z => 4*z.includesForEachSimilarlySituated≥3*z.highestCoverage)).length,
   metTest s.healthAndUniformExcessRelativeToCompensation,metTest e,metTest s.section410b2AiGroup,
   metTest (s.sameServiceRequirement && s.maximumServiceMonths≤36 && s.otherwiseEligibleAdmittedByNextPlanStartExceptSeparated),
   numbers (s.maximumServiceMonths≤36) s.maximumServiceMonths,metTest s.otherwiseEligibleAdmittedByNextPlanStartExceptSeparated,
   metTest x.allRelatedAndPredecessorsAggregated,taxLine reserved "Retain plan status.",baseLine reserved h.drawn,
   metTest (h.reserveComponentOrder && h.daysIfFinite.all (·≥180)),quarterDate reserved h.paidToIndividual,
   knownDollars cap,knownDollars cap,baseLine cap.isSome 2500,baseLine cap.isSome (cap.getD 0-2500),
   numbers cap.isSome ((cap.getD 0-2500)/50)]

def smallEmployerLines (x : ChoicePlan125) : List EstimateLine :=
  let p := x.menu.simple?
  let s := p.getD (safeMatching 0)
  let e := s.employer
  let d := s.design
  let ok := p.isSome && x.allRelatedAndPredecessorsAggregated
  let cond := fun b => metTest (ok && b)
  let all := cond (simpleYear s)
  let n := fun (f : PlanEntry → Bool) => numbers ok (s.employees.filter f).length
  let group := s.employees.filter fun t => t.eligible && !t.highlyCompensated414qOrKey416i
  let uniform := match d.terms with | .uniform r => some r | _ => none
  let matching := match d.terms with | .matchFormula v => v | _ => false
  let amount := fun (f : PlanEntry → Nat) => fractionLine (ok && matching) (group.map f).sum 100
  let offer := cond (s.employees.all (eachOffer d))
  let extension := e.establishedPlanWhileEligibleAndSameCoveredTrade
  let smallEmployer := cond (qualifiesEmployer e)
  [all,all,smallEmployer,all,cond (validDesign d && group.all (meetsRate d)),
   rateAtRow (ok && uniform.isSome && validDesign d) (uniform.getD 0) 10000,
   amount (fun t => min (6*t.compensation414s) (200*t.salaryReduction)),
   amount (fun t => 6*t.compensation414s),amount (fun t => 200*t.salaryReduction),cond matching,
   taxLine (ok && validDesign d) "Additional contributions permitted subject to rate test.",
   numbers ok group.length,baseLine ok (group.map (·.salaryReduction)).sum,numbers ok group.length,
   taxLine ok "Use §414(q).",taxLine ok "Use §416(i)(1).",offer,n (mustOffer d),n (fun t => t.eligible && t.canElectAllSubjectToTerms),
   n (fun t => !mustOffer d t),n (fun t => t.ageByClose<d.minimumAge),n (fun t => t.serviceMonthsAsOfTestingDate<d.minimumServiceMonths),
   n (·.excludedByBargainingAndGoodFaithOr410b3C),taxLine ok "May exclude §410(b)(3)(C) employees.",
   cond (d.minimumAge<21 || d.minimumServiceMonths<12),
   smallEmployer,cond (e.precedingComplete.any small || e.secondPrecedingComplete.any small),
   cond (e.precedingComplete.isNone && small e.reasonablyExpectedCurrent),
   cond extension,cond extension,cond extension,cond (extension && qualifiesEmployer e),
   taxLine (ok && extension && e.completeRelevantPriorAverages.any (fun z => z.days>0 && !grown z)) "Continuation ceases.",
   metTest x.allRelatedAndPredecessorsAggregated,metTest x.allRelatedAndPredecessorsAggregated,
   taxLine (ok && simpleYear s) "Relief limited to (b), §§79(d), 105(h), 129(d)(2),(3),(4),(8).",
   baseLine ok (group.map (·.compensation414s)).sum,
   taxLine (qualifiesMenu x.menu) "Apply §6039D.",taxLine (qualifiesMenu x.menu) "Apply implementing regulations."]

def cafeteriaPayroll (p : ChoicePlan125) := employeeChoiceLines p ++ smallEmployerLines p

def elected125 (n : Nat) : ChoicePlan125 :=
  ⟨2026,{menuSample n with taxableYearContainingEndOfPlanYear:=2026},healthFlex 3400,tour 180,false,true⟩

theorem contribution_year_and_key_share :
    choice125 2025 (healthFlex 3400)=some false ∧
    choiceIncome125 (elected125 25000)=some none ∧
    choiceIncome125 (elected125 25001)=some (some (2026,1800)) := by decide

end TaxLaw.IncomeDeductionsLaw
