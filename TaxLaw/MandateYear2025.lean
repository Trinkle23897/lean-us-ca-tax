import TaxLaw.FamilyCoverage
import TaxLaw.MarketEntries

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

inductive EssentialPolicy where
  | medicareA | medicaid | chip | armed | veterans | peaceCorps | nonappropriated
  | publicEmployer | privateEmployer | grandfatheredGroup | individual | grandfathered
  | recognizedOther | onlyExcepted1 | onlyExcepted234 | uninsured
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ExemptReligion where
  | none | recognizedExemption
  | certifiedReligiousHealing (attestedNoCountableMedicalServicesLastYear : Bool)
  deriving Repr, DecidableEq, ToJson, FromJson

structure SharingMinistry where
  exempt501c3 : Bool
  sharedBeliefsAndCostsWithoutStateLimits : Bool
  retainsSickMembers : Bool
  continuousSince19991231 : Bool
  independentAnnualPublicAudit : Bool
  deriving Repr, ToJson, FromJson

def SharingMinistry.qualifies (s : SharingMinistry) :=
  s.exempt501c3 && s.sharedBeliefsAndCostsWithoutStateLimits && s.retainsSickMembers &&
    s.continuousSince19991231 && s.independentAnnualPublicAudit

inductive RequiredPremium where
  | employee (annualSelfOnly : Nat)
  | eligibleFamily (annualApplicableFamilyContribution : Nat)
  | marketplace (annualLowestCostBronze fullYearPTC : Nat)
  deriving Repr, ToJson, FromJson

def RequiredPremium.cost : RequiredPremium → Nat
  | .employee self | .eligibleFamily self => self
  | .marketplace premium assistance => premium-assistance

structure PolicyMonth where
  policy : EssentialPolicy
  eligible911 : Bool := false
  bonaFidePossessionResident : Bool := false
  citizenNationalOrLawfullyPresent : Bool := true
  religious : ExemptReligion := .none
  ministryMember : Option SharingMinistry := none
  incarceratedAfterDisposition : Bool := false
  tribalMember : Bool := false
  hhsHardship : Bool := false
  requiredContribution : Option RequiredPremium := none
  /-- Use the independent California Form 3853 determination where it differs. -/
  caEssentialOverride : Option Bool := none
  deriving Repr, ToJson, FromJson

def PolicyMonth.applicable (m : PolicyMonth) :=
  m.citizenNationalOrLawfullyPresent && !m.incarceratedAfterDisposition &&
    m.religious != .recognizedExemption && m.religious != .certifiedReligiousHealing true &&
    !m.ministryMember.any (·.qualifies)

def PolicyMonth.essential (m : PolicyMonth) :=
  m.eligible911 || m.bonaFidePossessionResident ||
    ![EssentialPolicy.onlyExcepted1,.onlyExcepted234,.uninsured].contains m.policy

def PolicyMonth.cannotAfford (m : PolicyMonth) (addbackIncome : Nat) :=
  m.requiredContribution.any (fun p => Mandated.unaffordable addbackIncome p.cost)

def PolicyMonth.misses (m : PolicyMonth) (income : Nat) :=
  m.applicable && !m.essential && !m.tribalMember && !m.hhsHardship && !m.cannotAfford income

structure FederalCoveredMember where
  months : List PolicyMonth
  priorMissingMonths : Nat := 0
  dependentMAGIIfRequired : Option Int := none
  deriving Repr, ToJson, FromJson

/-- 26 CFR 1.5000A-3(j). Test the first gap shorter than three months,
    carrying last December's gap forward when testing January. -/
def firstFederalGap (previous : Nat) (absent : List Bool) : Option Mandated.Span :=
  (List.range absent.length).findSome? fun j =>
    if j>0 && absent[j-1]? == some true then none
    else
      let n := ((absent.drop j).takeWhile id).length
      let s := Mandated.Span.mk j (j+n) (if j==0 then previous else 0)
      if n>0 && s.duration<3 then some s else none

def FederalCoveredMember.gaps (s : FederalCoveredMember) (income adult : Nat) : Mandated.PersonalGap :=
  let missing := s.months.map (fun m => m.misses income)
  let first := firstFederalGap s.priorMissingMonths missing
  ⟨first.map (fun q => (q.fromZero+1,q.untilZero)),
    ((List.range 12).filter (Mandated.penalized missing first)).map (·+1),adult⟩

structure InsuranceFamily where
  caReturn : Mandated.Coverage
  federal911Excluded : Nat
  federalTaxFreeInterest : Nat
  federalThreshold6012 : Nat
  federalCostsIncludeExcludableSalaryReduction : Nat
  members : List FederalCoveredMember
  inspectPerson : Nat := 0
  inspectMonth : Nat := 1
  deriving Repr, ToJson, FromJson

def mergedIndividualCoverage (q : InsuranceFamily) : Option Mandated.Coverage := do
  let x := q.caReturn
  guard (q.members.length==x.membersHeadSpouseThenDependents.length &&
    !(q.members.take (1+x.beforeOtherCharges.base.household.spouse.toList.length)).any (·.dependentMAGIIfRequired.isSome))
  let paired ← (q.members.zip x.membersHeadSpouseThenDependents).mapM fun (f,c) => do
    guard (f.months.length==12 && c.facts.length==12)
    let months := (c.facts.zip f.months).map fun (m,y) =>
      {m with atLeastOneDayEssential := y.caEssentialOverride.getD y.essential}
    return {c with facts := months}
  return {x with membersHeadSpouseThenDependents := paired}

structure InsurancePayment where
  federalOwnMAGI : Int
  householdMAGI : Int
  federalGapsBeforeIncomeExemption : List Mandated.PersonalGap
  exemptForIncome : Bool
  both : Mandated.Effects
  deriving Repr, DecidableEq, ToJson

def coveredReturns (q : InsuranceFamily) : Option InsurancePayment := do
  let ca ← mergedIndividualCoverage q
  let returnValue ← (Personal.calculate ca.beforeOtherCharges).toOption
  let state ← (Mandated.includeCoverage ca).toOption
  let magi := returnValue.federal.line.agi + q.federal911Excluded + q.federalTaxFreeInterest
  let hh := magi + (q.members.filterMap (·.dependentMAGIIfRequired)).sum
  let affordable := (hh+q.federalCostsIncludeExcludableSalaryReduction).toNat
  let fs := (q.members.zip ca.membersHeadSpouseThenDependents).map (fun (f,c) =>
    f.gaps affordable c.firstAdultMonthOr13)
  return ⟨magi,hh,fs,hh < q.federalThreshold6012,state⟩

def coverageGapCase (months : Nat) : InsuranceFamily :=
  let days := (List.range 12).map fun i => PolicyMonth.mk
    (if i<months then .uninsured else .individual) false false true .none none false false false none none
  ⟨Mandated.alone [] 0 none,0,0,15750,0,[⟨days,0,none⟩],0,1⟩

theorem same_gap_three_months :
    (firstFederalGap 0 [true,true,true,false]).isNone ∧
    (Mandated.firstGap 0 [true,true,true,false]).isSome := by decide +kernel

theorem later_short_gap_after_long_winter :
    firstFederalGap 2 [true,false,true,false,true] = some ⟨2,3,0⟩ := by decide +kernel

end TaxLaw.BusinessCreditsLaw
