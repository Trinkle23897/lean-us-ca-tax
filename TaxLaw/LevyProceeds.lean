import TaxLaw.PropertySecurity
namespace TaxLaw.DueProcess
open SourceReading Procedure Merchants Lean
def lienDates (us : Bool) (filed notified requested : Date) (holidays : List Date)
    (alreadyUsed priorInvolvement waived : Bool) :=
  (TraderRights.businessAfter filed 5 holidays).map (fun fifth =>
    let endDate := days (if us then 30 else 15) fifth
    (if us then decide (filed.stamp ≤ notified.stamp ∧ notified.stamp ≤ fifth.stamp)
       else decide (fifth.stamp ≤ notified.stamp), endDate,
     !alreadyUsed && fifth.stamp < requested.stamp && requested.stamp ≤ endDate.stamp,
     !priorInvolvement || waived))
def afterRecording : Article "CA:19225" :=
  ⟨onFacts (fun q : Date × Date × Date × List Date × Bool × Bool × Bool =>
    let (filed,mailed2885,request,holidays,used,prior,waiver) := q
    lienDates false filed mailed2885 request holidays used prior waiver)⟩
structure Refusal where
  requiresSurrender : Bool
  notSurrenderedValue : Nat
  levyTax : Nat
  additionalInterest : Nat
  costs : Nat
  reasonableCause : Bool
def refusing (x : Refusal) :=
  let creditableIfRecovered := min x.levyTax x.notSurrenderedValue + x.additionalInterest
  let recoverable := creditableIfRecovered + x.costs
  let twicePenalty := if x.reasonableCause then 0 else recoverable
  (recoverable,twicePenalty,creditableIfRecovered)
def surrender : Article "US:6332" :=
  ⟨direct (fun x => x.requiresSurrender && x.notSurrenderedValue>0) refusing⟩
def produceBooks : Article "US:6333" :=
  ⟨direct (fun x : Bool × Bool × Bool => x.1 && x.2.1 && x.2.2)
      (fun (_levyMadeOrImminent,_controlledRelevantBooks,_demand) => "Exhibit to secretary.")⟩
structure Proceeds where
  collectedExcludingRefusalPenalty : Nat
  allowedExpenses : Nat
  taxDueOnPropertySold : Nat
  originalLevyLiability : Nat
  entitledAppliedAndProved : Bool
  deriving DecidableEq,Repr,ToJson,FromJson
structure PaidFromSale where
  expenses : Nat
  propertyTax : Nat
  levyCredit : Nat
  balanceStillDue : Nat
  surplus : Nat
  creditOrRefundEstablished : Option Nat
  deriving DecidableEq,Repr,ToJson
def distribute (x : Proceeds) : PaidFromSale :=
  let c := x.collectedExcludingRefusalPenalty
  let e := min c x.allowedExpenses
  let t := min (c-e) x.taxDueOnPropertySold
  let l := min (c-e-t) x.originalLevyLiability
  let s := c - e - t - l
  ⟨e,t,l,x.originalLevyLiability-l,s,if x.entitledAppliedAndProved then some s else none⟩
theorem exact_order (x : Proceeds) :
   let d := distribute x
   d.expenses+d.propertyTax+d.levyCredit+d.surplus=x.collectedExcludingRefusalPenalty ∧
   (d.levyCredit>0 → d.expenses=x.allowedExpenses ∧ d.propertyTax=x.taxDueOnPropertySold) ∧
   (d.surplus>0 → d.balanceStillDue=0) := by
  dsimp [distribute]; omega
def proceedsRule : Article "US:6342" := ⟨onFacts distribute⟩
def allowance : Article "US:6341" := ⟨onFacts (fun expensesDeterminedBySecretary : Nat => expensesDeterminedBySecretary)⟩
def recordSale : Article "US:6340" :=
  ⟨onFacts (fun x : Proceeds =>
    ("Record sale/redemption. Supply taxpayer copy without purchaser names.", (distribute x).levyCredit,(distribute x).balanceStillDue))⟩
inductive Officer where
  | sheriff | marshal | highwayPatrol | other
  deriving DecidableEq
def toCollect : Article "CA:19231" :=
  ⟨direct (fun x : Bool × Bool => x.1 && x.2)
    (fun (_authorizedFTB,_taxInterestPenaltyOrLien) => "May issue warrant.")⟩
def execution : Article "CA:19232" :=
  ⟨direct (fun p : Officer => p != .other) (fun _ => "Writ of execution force, levy and sale rules.")⟩
structure Costs where
  executionEquivalent : Nat
  separatePublication : Nat
  ftbApprovedPublication : Bool
  leviedUnder19231 : Bool
  otherReasonableSaleCosts : Nat
def advance (x : Costs) := x.executionEquivalent + if x.ftbApprovedPublication then x.separatePublication else 0
def payAdvance : Article "CA:19233" := ⟨onFacts advance⟩
def owedByTaxpayer : Article "CA:19234" := ⟨onFacts advance⟩
def extraCosts : Article "CA:19235" :=
  ⟨direct Costs.leviedUnder19231 (fun x => advance x + x.otherReasonableSaleCosts)⟩
end TaxLaw.DueProcess
