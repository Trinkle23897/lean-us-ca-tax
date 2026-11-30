import TaxLaw.DisasterReceipts
import TaxLaw.DebtAndService
import TaxLaw.QuarterClose

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

def scraRows (facts : Redress.SCRA × Bool × Bool) : List EstimateLine :=
  let x := facts.1
  let correct := (ProtectedLaw.civilRelief x).isSome
  let on := correct && ProtectedLaw.open2003 facts.2
  let p := Redress.protectedAmounts x
  let r := on && !x.caDomicile
  let exempt := baseLine r p.removeFromGrossRateBaseAMTAndCASources
  [numbers (on && x.coveredActionByOrAgainstMemberOrSuccessor) p.daysCounted ++
     missingEstimate (x.qualifiedService && !correct) "Check overlapping service days",
   [clause (on && x.qualifyingPreServiceDebtDuringService) False (.rate p.rateBps 10000)],
   taxLine on "Apply service residency rules",
   taxLine (on && p.presenceCannotEstablishResidence) "Presence solely on orders does not confer residence",
   exempt,exempt,taxLine (on && p.reservationResidentAndPayFromReservation) "Reservation residence and source of pay",
   taxLine r "California nondomiciliary",exempt,exempt,exempt,exempt,
   [clause r False (.signedDollars p.AGIForLimits)],taxLine on "SCRA definitions",
   taxLine on "Section 511(e) definition",taxLine (ProtectedLaw.open2003 facts.2) "Assessment or refund period open on December 19, 2003"]

def designatedRows (x : Uniform.Hazard) : List EstimateLine :=
  let zone := Uniform.designated x
  let sec := fun n => taxLine (zone && x.sectionOr2a3 == n) "Treat as covered area for this provision"
  [taxLine zone "Hazardous duty area treated as combat zone",sec 2,sec 112,sec 692,sec 7508,
   taxLine zone "Within applicable special-pay period"]

structure MonthlyService where
  salary : Uniform.Combat
  order : Option ProtectedLaw.ExecutiveOrder
  missing : Option ProtectedLaw.Missing
  deriving Repr, ToJson, FromJson

def missingInMonth (x : MonthlyService) : Option ProtectedLaw.Missing :=
  x.missing.filter fun m =>
    let d := m.missingDayInPayMonth
    let stamp : California.Date := ⟨d/10000,d/100%100,d%100⟩
    stamp.valid && d/100 == x.salary.month.stamp/100 &&
      ProtectedLaw.absentPay m == some x.salary.activePay

def actualMonth (x : MonthlyService) : Uniform.Combat :=
  let inZone := x.order.any fun o =>
    let d := o.oneServiceDay
    let day : California.Date := ⟨d/10000,d/100%100,d%100⟩
    day.valid && d/100 == x.salary.month.stamp/100 && ProtectedLaw.activeDay o
  {x.salary with enteredDesignatedZoneDuringActivePeriod := inZone,
                 qualifiedMissingStatusNotUnauthorized := (missingInMonth x).isSome}

def isAdmitted (s : Uniform.Combat) :=
  s.conflictEnded.all (fun d => d.valid) &&
    Uniform.zoneMonth {s with enteredDesignatedZoneDuringActivePeriod := false}

def nonpensionPay (x : MonthlyService) : Option Nat :=
  let s := actualMonth x
  if s.conflictEnded.any (fun d => !d.valid) then none else ProtectedLaw.paidMonth s

def servicePayRows (x : MonthlyService) : List EstimateLine :=
  let s := actualMonth x
  let pay := nonpensionPay x
  let n := baseLine pay.isSome
  let amt := fun (b : Bool) => baseLine (pay.isSome && b) (pay.getD 0)
  let commissioned := s.rank == .commissioned
  let entries := fun (rankMatch : Bool) =>
    [amt (rankMatch && Uniform.zoneMonth s),amt (rankMatch && s.enteredDesignatedZoneDuringActivePeriod),
     amt (rankMatch && isAdmitted s),
     taxLine (rankMatch && s.vietnam && s.month.stamp>19780131) "No hospitalization rule after January 1978"]
  let missing := missingInMonth x
  entries (!commissioned) ++ entries commissioned ++
   [taxLine pay.isSome "Defined terms",taxLine (s.rank == .warrant) "Warrant officer outside commissioned ceiling",
    taxLine (x.order.any fun o => o.coversPresentOrEarlierProvision && o.inDesignatedArea) "Area designated by executive order",
    taxLine s.enteredDesignatedZoneDuringActivePeriod "Service during designated period",
    n s.activePay,n (Uniform.maximum s),n s.highestBasicPay,n s.authorizedSpecialPay,
    amt (missing.any fun m => m.armedForcesAnd551Missing && !m.officialUnauthorizedAbsence552c),
    amt (missing.any (·.civilEmployeeActiveAndMissing5561)),
    taxLine missing.isSome "Within Vietnam period following qualifying service"]

def serviceSalary (rank : Uniform.Rank) : MonthlyService :=
  ⟨ProtectedLaw.soldier rank, some ⟨true,true,20250901,some 20250908,20250908⟩,none⟩

theorem last_service_day :
    nonpensionPay (serviceSalary .commissioned) = some 10983 ∧
    nonpensionPay (serviceSalary .warrant) = some 12000 ∧
    nonpensionPay {(serviceSalary .commissioned) with order := some ⟨true,true,20250901,some 20250908,20250909⟩} = none :=
  by decide +kernel

structure Benefit134 where
  memberOrDependentByService : Bool
  paid : Nat
  benefit : Uniform.Allowance
  cashUnderThenLaw : Bool
  indexedObjectiveChange : Bool
  authorizedDeathIncrease : Bool
  independentIncomeExclusion : Bool
  deriving Repr, ToJson, FromJson

def militaryAllowance (x : Benefit134) : Nat :=
  let indexed := x.cashUnderThenLaw && x.indexedObjectiveChange
  let b := match x.benefit with
    | .fixed19860909 ex a n => Uniform.Allowance.fixed19860909 ex a (if indexed || x.authorizedDeathIncrease then n else 0)
    | v => v
  if x.memberOrDependentByService then Uniform.qualify x.paid b else 0

def allowanceRows (x : Benefit134) : List EstimateLine :=
  let code := match x.benefit with
    | .fixed19860909 true .. => 1 | .dependentCareAtEnactment => 4
    | .travel2613 => 5 | .stateBonusOnlyForCombat => 6 | _ => 0
  let ok := x.memberOrDependentByService
  let money := militaryAllowance x
  let item := fun k => baseLine (ok && code == k) money
  let old := ok && code == 1
  let indexEligible := x.cashUnderThenLaw && x.indexedObjectiveChange
  [baseLine ok money,taxLine ok "Qualified military benefit",item 1,taxLine ok "Service-related benefit",item 1,
   taxUnless ok (money > 0 || x.independentIncomeExclusion) "No exclusion based only on service status",
   item 1,taxLine x.independentIncomeExclusion "Independent Code exclusion",
   taxUnless old (indexEligible || x.authorizedDeathIncrease) "Freeze at September 9, 1986",
   baseLine (old && indexEligible) money,taxLine (old && x.cashUnderThenLaw) "Cash adjustment under then-existing rule",
   taxLine (old && x.indexedObjectiveChange) "Adjustment by permitted fluctuation",
   baseLine (old && x.authorizedDeathIncrease) money,item 4,item 5,item 6]

def portfolioInterest (z : ProtectedLaw.Declaration × Option ProtectedLaw.OneAsset) : List EstimateLine :=
  let x := z.1
  let f := x.items
  let on := ProtectedLaw.letter x
  let anyBasis := on && Mutual.eligible f
  let own := f.quarters.all (fun v => 2*v.exemptObligations ≥ v.assets)
  let funds := f.quarters.all (fun v => 2*v.otherRIC ≥ v.assets)
  let pay := baseLine on
  let n := Mutual.excess f
  let post := Mutual.usePost f
  let rate := fun (ok : Bool) =>
    [clause (ok && anyBasis && ProtectedLaw.adjustExcess f) False
      (Effect.fractionalDollars (n*f.individualReported) (Mutual.denominator f))]
  let a := z.2.bind ProtectedLaw.atClose
  let amount := (ProtectedLaw.singleDistribution x).getD ⟨0,1,0⟩
  let value := [clause anyBasis False (Effect.fractionalDollars amount.numerator amount.denom)]
  [taxLine (on && own) "At least half exempt California obligations every quarter",
   taxLine on "Define exempt-interest dividend",pay f.reportedAggregate,pay n,
   pay (f.fundIncomeExempt-f.disallowedCostsAndPremium),
   [clause anyBasis (n>0) (.dollars f.individualReported)],
   baseLine (anyBasis && n>0) amount.asReportedInWholeUnits,
   rate (!post),rate post ++ baseLine (anyBasis && post && !f.paidPostDecember) 0,
   baseLine (on && f.reportedPostDecember.isSome) (f.reportedPostDecember.getD 0),pay f.individualReported,
   taxLine (on && x.portfolioOnly) "Qualified segregated series",
   baseLine a.isSome (a.getD 0) ++ missingEstimate (a.isNone && z.2.isSome) "Check subsidiary ceiling and good-faith valuation",
   value, taxLine (on && funds) "Qualified fund of funds exception",taxLine (x.yearStart≥20101223) "Apply amended definitions"]

def halfDividend (last : Nat) : ProtectedLaw.Declaration × Option ProtectedLaw.OneAsset :=
  (⟨true,false,false,false,true,false,20250101,Mutual.reporting last⟩,none)

theorem last_quarter_and_exclusion :
    (ProtectedLaw.singleDistribution (halfDividend 50000).1).map (·.asReportedInWholeUnits) = some 6000 ∧
    (ProtectedLaw.singleDistribution (halfDividend 49999).1).map (·.asReportedInWholeUnits) = some 0 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
