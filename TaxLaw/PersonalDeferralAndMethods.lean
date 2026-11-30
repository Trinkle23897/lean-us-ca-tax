import TaxLaw.FederalRateYears
import TaxLaw.YearsAndShortReturns
import TaxLaw.MethodsInCalifornia
import TaxLaw.EmploymentAndLoss

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open CarryLaw (AccountingRule PlanAmounts BusinessBook DeferredCharge ActChanges)
open AccountingYear (ShortFacts)

def stateAccounting (input : AccountingRule × Bool × PlanAmounts) : List EstimateLine :=
  let (k,separateText,x) := input
  let method := CarryLaw.applyingE (k,separateText)
  let omitted := fun (s : AccountingRule) => taxLine (k==s && method==.disapplied) "Disregard provision"
  let plan := method==.currentFederal
  let current := plan && x.deductionYear≥2002
  let p := CarryLaw.deferredBasis x
  [taxLine (method==.specifiedDate) "Apply subchapter E at conformity date" ++
      missingEstimate separateText "Locate separate provision",
   omitted .deposit444c1,omitted (.time451b true),baseLine plan p.1,
   baseLine (plan && x.deductionYear<2025) x.maximumUnder20100101Including414v,
   baseLine current p.2.1,taxLine (current && p.2.1>0) "Recover basis under section 17085",
   taxLine (current && p.2.2) "Exclude related earnings until distribution under plan or law",
   omitted .energy451k,omitted .deferral457A]

def shortStateTax (q : ShortFacts × AnnualTaxLaw.ShortPersonal) : List EstimateLine :=
  let short := q.1
  let taxed := AnnualTaxLaw.personalShare true q.2
  let filed := !short.company && (AnnualTaxLaw.returnRules true short).1
  let ok := filed && short.months == q.2.months && taxed.isSome
  [taxLine (filed && short.boardTerminationApplicable) "FTB jeopardy termination requires a short return",
   baseLine ok (taxed.getD (0,0)).2 ++ missingEstimate (filed && !ok) "Check section 17054 credit and period"]

def matchedYear (x : ShortFacts) : List EstimateLine :=
  let r := AnnualTaxLaw.returnRules true x
  let person := !x.company
  [taxLine (person && r.2) "Year satisfies federal match or state exception" ++
     taxLine (person && !r.2) "FTB initiation or approval required",
   taxLine (person && x.federalShortRequired && r.1) "Federal short return period is a taxable year under 17552"]

structure LivestockSale1997 where
  periodStart : California.Date
  sold : California.Date
  floodDroughtOrOtherWeather : Bool
  otherwise451gIncludingElection : Bool
  proceedsAboveOrdinary : Nat
  deriving Repr,ToJson,FromJson

def stateWeatherElection (q : LivestockSale1997) : List EstimateLine :=
  let after96 := q.sold.valid && q.periodStart.valid && q.periodStart.stamp≤q.sold.stamp && q.sold.year>1996
  let applies := after96 && q.periodStart.year<1998
  [baseLine (applies && q.floodDroughtOrOtherWeather && q.otherwise451gIncludingElection) q.proceedsAboveOrdinary,
   quarterDate after96 q.sold,taxLine (q.periodStart.year≥1998) "Former substitution expired"]

def exceptedInstallments (q : ActChanges × DeferredCharge) : List EstimateLine :=
  let x := q.1
  let two := CarryLaw.twoIncreases q.2
  let income := CarryLaw.installmentRules x
  let transition := fun (ok : Bool) =>
    [clause (income.isSome && ok) False (.signedDollars x.adjustment481),
     clause (income.isSome && ok) False (.rate 1 2)]
  let modern : Bool := 1990≤x.year
  [taxLine true "Apply 811(c)(4),(6),(7) as modified",
   taxLine (1987≤x.year) "Section 812 method disallowance",taxLine modern "Apply repeal of section 453C",
   baseLine q.2.qualifying453l2BPaymentReceivedThisYear two.1,taxLine modern "Use modified start dates",
   taxLine modern "Section 10202 on dispositions",taxLine modern "Section 10204 on costs",
   transition (x.year==x.firstYear || x.year==x.secondYear) ++ missingEstimate income.isNone "Identify first two years",
   transition (x.year==x.firstYear),transition (x.year==x.secondYear),
   baseLine q.2.qualifying453AOutstandingAtClose two.2,
   taxLine q.2.qualifying453AOutstandingAtClose "Maximum section 17041 rate"]

def excessTrade2025 (q : BusinessBook) : List EstimateLine :=
  let s := CarryLaw.checkExcess true q
  let r := s.getD ⟨0,0,0,0,0⟩
  let amount := baseLine s.isSome
  [taxLine true "Omit farm-loss limitation of 461(j)",
   amount r.currentNotAllowed ++ missingEstimate s.isNone "Verify owner, basis, at-risk, passive and capital amounts",
   numbers true 2019 ++ amount (Loss.threshold q.joint),
   amount r.leavesAsExcess,amount q.priorCaliforniaExcess ++ amount r.previousReleased,
   [clause s.isSome False (.signedDollars r.adjustedIncome)],
   taxLine q.ownerYearBasisRiskAndPassiveResolved "Apply section 17561 first",
   taxLine true "Omit 2304(a) and (b) except employee amendment",
   [clause True False (.signedDollars q.employeeNetExcluded)],
   taxLine true "Omit P.L.117-2 extension",taxLine true "Omit P.L.117-169 extension"]

theorem reconciliation_of_state_balance (q : BusinessBook) (s : Loss.BusinessUse)
    (h : CarryLaw.checkExcess true q = some s) :
    s.leavesAsNOL = 0 ∧
    s.leavesAsExcess + s.previousReleased = s.currentNotAllowed + q.priorCaliforniaExcess := by
  unfold CarryLaw.checkExcess at h
  cases c : CarryLaw.classifiedBusiness true q <;> simp [c] at h
  subst s
  simp [Loss.resolve]
  omega

def capitalAtWork := CarryLaw.lossAtWork (-6000)

theorem wages_and_loss_classes :
    (CarryLaw.checkExcess true capitalAtWork).map (·.leavesAsExcess) = some 2000 ∧
    (CarryLaw.checkExcess false capitalAtWork).map (·.leavesAsNOL) = some 0 ∧
    (CarryLaw.checkExcess true {capitalAtWork with employeeNetExcluded := 0}).map (·.leavesAsExcess) = some 2000 :=
  by decide +kernel

end TaxLaw.IncomeDeductionsLaw
