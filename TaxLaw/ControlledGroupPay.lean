import TaxLaw.BusinessExpenseDisallowances

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open AnnualTaxLaw

structure CoveredExecutive where
  employee : Officer
  corporation12registration : Bool
  corporation15dreports : Bool
  group414bcmO : Bool
  taxpayerIsListedMember : Bool
  aggregatedTopFive : Bool
  totalBeforeExceptions : Nat
  protectedContract1993 : Nat
  qualifiedPlan3121 : Nat
  reasonablyTaxFreeBenefits : Nat
  disallowed280G : Nat
  payment4985 : Nat
  groupOtherApplicablePay : Nat
  otherMemberAlsoPays : Bool
  payableToOtherIncludingAfterDeath : Bool
  deriving Repr, ToJson, FromJson

def baseOfficers (x : CoveredExecutive) :=
  officer false {x.employee with oneOfFiveAdditional:=false}

def isControlled162 (x : CoveredExecutive) := x.group414bcmO && x.employee.startYear≥2026

def specified162 (x : CoveredExecutive) :=
  if isControlled162 x then baseOfficers x || (x.employee.startYear≥2027 && x.aggregatedTopFive)
  else officer false x.employee

def exceptions162 (x : CoveredExecutive) := x.protectedContract1993+x.qualifiedPlan3121+x.reasonablyTaxFreeBenefits

def applicablePay162 (x : CoveredExecutive) := x.totalBeforeExceptions-exceptions162 x

def allocated162 (x : CoveredExecutive) :=
  isControlled162 x && x.otherMemberAlsoPays && applicablePay162 x+x.groupOtherApplicablePay>1000000

def ceiling162 (x : CoveredExecutive) : Option (Nat × Nat) :=
  if x.employee.startYear<2025 || exceptions162 x>x.totalBeforeExceptions ||
      !(x.corporation12registration || x.corporation15dreports) || !specified162 x ||
      (!x.taxpayerIsListedMember && !allocated162 x) then none
  else
    let k := applicablePay162 x
    let (n,d) := if allocated162 x then (1000000*k,k+x.groupOtherApplicablePay) else (1000000,1)
    some (n-(x.disallowed280G+x.payment4985)*d,d)

def publicPayRows (x : CoveredExecutive) : List EstimateLine :=
  let cap := ceiling162 x
  let (n,d) := cap.getD (0,1)
  let e := x.employee
  let k := applicablePay162 x
  let v := baseLine cap.isSome
  [fractionLine cap.isSome (k*d-n) d,metTest (x.corporation12registration || x.corporation15dreports),
   metTest x.corporation12registration,metTest x.corporation15dreports,metTest (specified162 x),
   metTest e.chiefOrActingAnyPart,metTest e.oneOfTopThreeSubjectOrWouldBeSubject,
   metTest (e.startYear≥2027 && (if isControlled162 x then x.aggregatedTopFive else e.oneOfFiveAdditional)),
   metTest e.everCoveredABHereOrPredecessorSince2017,metTest e.oneOfTopThreeSubjectOrWouldBeSubject,
   v k,v k,v x.protectedContract1993,v (x.qualifiedPlan3121+x.reasonablyTaxFreeBenefits),v x.qualifiedPlan3121,
   v x.reasonablyTaxFreeBenefits,taxLine cap.isSome "Disregard §3121(v)(1).",v x.disallowed280G,v x.payment4985,
   taxLine (cap.isSome && x.payableToOtherIncludingAfterDeath) "Still treated as remuneration."]

def groupPayRows (x : CoveredExecutive) : List EstimateLine :=
  let cap := ceiling162 x
  let isGroup := isControlled162 x && (x.corporation12registration || x.corporation15dreports)
  let shared := isGroup && allocated162 x && cap.isSome
  let k := applicablePay162 x
  let sum := k+x.groupOtherApplicablePay
  let fixed := fractionLine shared (1000000*k) sum
  let who := metTest (isGroup && specified162 x)
  [metTest isGroup,who,metTest shared,taxLine shared "All related payers subject.",
   fixed,fixed,baseLine shared k,baseLine shared sum,who,metTest (isGroup && baseOfficers x),
   metTest (isGroup && x.employee.startYear≥2027 && x.aggregatedTopFive),metTest x.group414bcmO]

structure SpecialRemuneration where
  approvedAggregates : Bool
  serviceYear : Nat
  deductionYear : Nat
  deferred : Bool
  applicableDeductible : Nat
  priorDeferredPay : Nat
  immediatePayForSameServiceYear : Nat
  paired280Gand4985 : Nat
  troubledAllYears : Nat
  directPurchasesOnly : Bool
  yearsOverlapStatutoryTarpWindow : Bool
  firstCrossingYear : Nat
  principalExecutiveOrFinancial : Bool
  topThreeForProgramPeriod : Bool
  continuingCoveredExecutive : Bool
  healthInsuranceIssuer : Bool
  allHealthPremiums : Nat
  minimumEssential : Nat
  employeeOfficerDirector : Bool
  providesServices : Bool
  deriving Repr, ToJson, FromJson

def excessSpecialPay (x : SpecialRemuneration) :=
  let used := if x.deferred then x.immediatePayForSameServiceYear+x.priorDeferredPay else 0
  x.applicableDeductible - (500000-used-x.paired280Gand4985)

def specialPayRows (x : SpecialRemuneration) : List EstimateLine :=
  let start := x.serviceYear
  let valid := x.approvedAggregates && (if x.deferred then x.deductionYear>start else x.deductionYear==start)
  let tarp := x.approvedAggregates && x.troubledAllYears>300000000 && !x.directPurchasesOnly
  let calendar := tarp && x.yearsOverlapStatutoryTarpWindow && x.firstCrossingYear≤start
  let ceo := x.principalExecutiveOrFinancial || x.topThreeForProgramPeriod || x.continuingCoveredExecutive
  let emergency := valid && calendar && ceo
  let top := metTest x.topThreeForProgramPeriod
  let insurer := x.healthInsuranceIssuer && x.allHealthPremiums>0 && x.minimumEssential≤x.allHealthPremiums
  let early := insurer && 2010≤start && start≤2012
  let late := insurer && start≥2013 && 4*x.minimumEssential≥x.allHealthPremiums
  let medical := valid && x.deductionYear≥2013 && (early || late) && (x.employeeOfficerDirector || x.providesServices)
  let rules := fun k => taxLine k "Apply Treasury guidance."
  let first := fun b =>
    [baseLine b (excessSpecialPay x),baseLine (b && !x.deferred) (excessSpecialPay x),
     baseLine (b && x.deferred) (excessSpecialPay x),baseLine (b && x.deferred) x.immediatePayForSameServiceYear,
     baseLine (b && x.deferred) x.priorDeferredPay]
  let pay := fun b flag => baseLine (b && x.deferred==flag) x.applicableDeductible
  first emergency ++
  [metTest tarp,baseLine tarp x.troubledAllYears,metTest x.directPurchasesOnly,metTest x.approvedAggregates,
   metTest calendar,metTest (calendar && start==x.firstCrossingYear),metTest x.yearsOverlapStatutoryTarpWindow,
   numbers tarp x.firstCrossingYear,metTest (calendar && start>x.firstCrossingYear),
   metTest ceo,metTest ceo,metTest x.principalExecutiveOrFinancial,top,top,top,top,metTest x.continuingCoveredExecutive,
   pay emergency false,pay emergency true,baseLine emergency x.paired280Gand4985,rules emergency] ++ first medical ++
  [metTest (early || late),metTest insurer,metTest (early || late),metTest early,metTest late,metTest x.approvedAggregates,
   pay medical false,pay medical true,metTest (x.employeeOfficerDirector || x.providesServices),
   metTest x.employeeOfficerDirector,metTest x.providesServices,baseLine medical x.paired280Gand4985,rules medical]

def sharedPay (amount : Nat) : CoveredExecutive :=
  ⟨⟨2026,true,false,false,false⟩,true,false,true,true,false,750000,0,0,0,0,0,amount,true,false⟩

theorem cap_allocation_trigger :
    ceiling162 (sharedPay 250000)=some (1000000,1) ∧
    (ceiling162 (sharedPay 750000)).map (fun pair => pair.1/pair.2)=some 500000 := by decide

end TaxLaw.IncomeDeductionsLaw
