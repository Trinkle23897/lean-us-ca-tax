import TaxLaw.MandatedCosts
namespace TaxLaw.LevyAuthority
open SourceReading Procedure Merchants Lean
def threshold (cents : Nat) := decide (20000<cents)
def loss2230 (estimated untaxed1973 collectionCost : Nat) :=
 estimated - (untaxed1973 + collectionCost)
def reimbursementPools5 (loss : Nat) := (loss,4*loss)
theorem no_loss_of_fifths (c : Nat) :
 (reimbursementPools5 c).1 + (reimbursementPools5 c).2 = 5*c := by
 unfold reimbursementPools5
 omega
theorem two_hundred_both_rules : threshold 20000=false ∧ below 20000 20000=false := by decide
def reportCut10 (missed : Bool) (prior : Nat) := if missed then min prior 5000000 else 0
theorem bounded_cut (late : Bool) (n : Nat) :
 reportCut10 late n ≤ n ∧ reportCut10 late n ≤ 5000000 := by unfold reportCut10; split <;> omega
structure DebtRate where
 date : Date
 voterApproval : Bool
 bondForRealProperty : Bool
 yes : Nat
 voting : Nat
 appliedLastYearPpm : Nat
 deriving Repr,ToJson,FromJson
def addedRate (d : DebtRate) :=
 if d.voterApproval && (d.date.stamp < 19780701 ||
   (d.date.stamp ≥ 19860604 && d.bondForRealProperty && d.voting>0 &&
   d.yes≤d.voting && 3*d.yes≥2*d.voting)) then d.appliedLastYearPpm else 0
theorem missing_votes_after (d : DebtRate) (h : d.date.stamp ≥ 19780701)
 (hh : 3*d.yes<2*d.voting) : addedRate d=0 := by
 unfold addedRate
 split <;> grind
def unsecuredCeiling (year : Nat) (articleXIII12b : Bool) (rates : List DebtRate) : Option Nat :=
 if year<1979 || articleXIII12b then none else some (10000+(rates.map addedRate).sum)
def classifiedLoss : Article "CA:2229" :=
  ⟨onFacts (fun q : Date × Nat × Bool × Bool × Bool × Nat =>
    let (date,year,excludedSection,typeTaxed,approved,qualifyingLoss) := q
    if after date && year≥1973 && !excludedSection && typeTaxed && approved then some (California.Date.mk year 9 30,California.Date.mk year 12 30,California.Date.mk (year+1) 4 30, qualifyingLoss,2) else none)⟩
def localSalesLoss : Article "CA:2230" :=
  ⟨onFacts (fun q : Date × Bool × Bool × Nat × Nat × Nat =>
    let (statute,appropriated,alternative,annual,notTaxed,cost) := q
    if after statute && appropriated && !alternative then some (reimbursementPools5 (loss2230 annual notTaxed cost)) else none)⟩
def reviewBudget : Article "CA:2230.5" :=
  ⟨onFacts (fun q : Nat × Nat × Nat =>
    let (year,netProperty,netSales) := q
    if year≥1978 then some (netProperty+netSales) else none)⟩
def anyPublic : Article "CA:2232" :=
  ⟨onFacts (fun publicPurpose : Bool => publicPurpose)⟩
def combining : Article "CA:2233" :=
  ⟨onFacts (fun q : Bool × Nat × List Nat × Bool × Bool × Bool =>
    let (aggregateSignificant,single,sameMandateGroup,authorizedFiscalAgent,feasible,subsequentGrouped) := q
    (aggregateSignificant, !subsequentGrouped && threshold single, authorizedFiscalAgent && feasible && threshold sameMandateGroup.sum))⟩
def controllerProcedure : Article "CA:2235" :=
  ⟨CivicProperty.institution "File direct and indirect cost claims under 2229 or 2231 in the Controller’s prescribed manner."⟩
def reportDebt : Article "CA:2237.2" :=
  ⟨onFacts (fun q : Bool × Bool × Date =>
    let (aboveLimit,countyOrSupervisorDistrict,endOfYear) := q
    if aboveLimit then some (countyOrSupervisorDistrict, California.Statute.plusDays 90 endOfYear) else none)⟩
def reduceNext : Article "CA:2237.4" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (failedOct1,prior) := q
    reportCut10 failedOct1 prior)⟩
def mayAdd : Article "CA:2237.5" :=
  ⟨onFacts (fun q : Nat × Bool × List DebtRate =>
    let (year,exception,debt) := q
    unsecuredCeiling year exception debt)⟩
def articleApplies : Article "CA:2240" :=
  ⟨onFacts (fun provisionNo : Nat => provisionNo == 2229 || provisionNo == 2230)⟩
def counsel : Article "CA:2241" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (introduced,amended) := q
    if introduced || amended then some "Assess reimbursement without regard to override and publish reasons in digest." else none)⟩
def financeHearing : Article "CA:2242" :=
  ⟨onFacts (fun counselRequired : Bool => if counselRequired then some "Finance estimates for the committees before hearings." else none)⟩
def estimatedYears : Article "CA:2243" :=
  ⟨onFacts (fun begins : Date => if begins.month=7 ∧ begins.day=1 then 1 else 2)⟩
def floor : Article "CA:2244" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (amended,requiresPayment) := q
    if amended && requiresPayment then some "Immediately notify the presiding officer and publish in the journal." else none)⟩
def detention : Article "CA:2246.2" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat × Nat =>
    let (covered,officialFinding,priorTotal,statewideIncrease,qualifyingExcess) := q
    if covered && officialFinding && 100*statewideIncrease>priorTotal then some (qualifyingExcess,2) else none)⟩
end TaxLaw.LevyAuthority
