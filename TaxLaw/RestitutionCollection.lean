import TaxLaw.FuelEnforcement
import TaxLaw.ExciseModifiedRates
import TaxLaw.ExciseManagedAudit
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

inductive RestitutionCollector where
  | ftb | board | stateController | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure RestitutionAccount where
  asOf : Date
  imposedByCourt : Bool
  courtHadJurisdiction : Bool
  criminalOffense : Bool
  payableTo : RestitutionCollector
  restitution : Bool
  otherAmountDueOn : Option Date
  recordedByTaxAgency : Option Date
  orderCents : Nat
  accruedInterestCents : Nat
  satisfiedCents : Nat
  orderedInvestigationCostsCents : Nat
  investigationCostsIncurredCents : Nat
  appliedToInvestigationCents : Nat
  ordinaryRateBP : Nat
  rate19521 : InterestDay
  rate6591_5 : Observations
  additionalProvisionPart : String
  provisionRelevant : Bool
  conflictsWithOrderSection : Bool
  deriving Repr, ToJson, FromJson
def restitutionPayee : String → RestitutionCollector
  | "19722" => .ftb | "8407" => .stateController | _ => .board
def restitutionParts : String → List String
  | "7157" => ["1","1.5","1.6","1.7"]
  | "19722" => ["10","10.2","10.7","11"]
  | "30483" => ["13"]
  | "60709" => ["31"]
  | "8407" => ["2"]
  | _ => []
def restitutionStart (src : String) := if src == "19722" then 20110101 else 20120101
def restitutionDue (q : RestitutionAccount) :=
  if q.restitution then q.recordedByTaxAgency else q.otherAmountDueOn
def restitutionAuthorized (src : String) (q : RestitutionAccount) :=
  q.asOf.valid && q.asOf.stamp ≥ restitutionStart src && q.imposedByCourt && q.courtHadJurisdiction &&
    q.criminalOffense && q.payableTo == restitutionPayee src &&
    (restitutionDue q).any (fun d => d.valid && d.stamp ≤ q.asOf.stamp)
def restitutionRate (src : String) (q : RestitutionAccount) :=
  let adjusted := if src == "19722" then adjustedRateBP
    {q.rate19521 with day := q.asOf, overpayment := false, addition19136Or19142 := false}
    else modifiedAnnualRate true q.rate6591_5 q.asOf
  adjusted.map (max q.ordinaryRateBP)
def restitutionTerms (src : String) (q : RestitutionAccount) : FuelSale.CriminalBalance :=
  let collector := match restitutionPayee src with
    | .ftb => "FTB" | .stateController => "Controller" | _ => "Board"
  let chapter := match src with | "60709" => 7 | "30483" => 5 | "19722" => 0 | _ => 6
  FuelSale.criminalBalance collector chapter
    ⟨q.asOf,restitutionAuthorized src q,q.restitution,q.recordedByTaxAgency.getD q.asOf,
     q.orderCents,q.accruedInterestCents,q.satisfiedCents,q.ordinaryRateBP,(restitutionRate src q).getD 0⟩
def retainedInvestigationCosts (q : RestitutionAccount) :=
  min (min q.orderedInvestigationCostsCents q.investigationCostsIncurredCents)
    (min q.appliedToInvestigationCents (min q.satisfiedCents q.orderCents))
def restitutionOrderRows (src excludedLimit : String) (q : RestitutionAccount) : Plan Effect :=
  let active := restitutionAuthorized src q
  let charged := active && q.recordedByTaxAgency.any (fun d => d.valid && d.stamp ≤ q.asOf.stamp)
  let income := src == "19722"
  let terms := restitutionTerms src q
  let rate := restitutionRate src q
  let linked := active && (restitutionParts src).contains q.additionalProvisionPart
  let shared := [
    [clause active False (.instruction (terms.collector ++ " may use delinquent-tax remedies including earnings withholding and levy under CCP 706.070.")),
     clause active False (.cents terms.balance),
     clause (q.imposedByCourt && (restitutionDue q).isNone) False (.review "Establish the payable date under the order or tax agency's restitution record.")],
    [clause (active && q.restitution) False (.instruction "Restitution is final and payable when established on the tax agency's records."),
     clause (active && q.restitution) False (.deadline ((restitutionDue q).getD q.asOf))],
    directRow (linked && q.provisionRelevant && !q.conflictsWithOrderSection)
      "Incorporate this relevant and consistent provision in the collection.",
    directRow (active && q.satisfiedCents > 0) "No credit or refund of amounts paid or applied under this section.",
    [clause charged False (.instruction (if income then "Interest accrual is mandatory from entry on FTB records." else
       "Interest may accrue from and after entry on board records.")),
     clause charged False (.deadline terms.interestFrom),
     clause (charged && rate.isSome) False (.rate terms.mayAccrueBP 1),
     clause (charged && rate.isNone) False (.review "Verify the adjusted rate to compare with the order rate for this date.")],
    directRow active ("Disregard the otherwise applicable collection time limit in " ++ excludedLimit ++ "."),
    directRow (active && terms.lienMayExtend) "Record or extend notice of a state tax lien at any time until paid in full including interest."]
  let cost := [clause (active && income) False (.instruction "FTB may retain court-ordered reimbursement for FTB investigation costs."),
    clause (active && income) False (.cents (retainedInvestigationCosts q))]
  ⟨src,shared ++ (if income then [cost] else []) ++
    [directRow active "The collection rule reaches amounts payable before, on or after its operative date."]⟩
def restitutionExample (src : String) : RestitutionAccount :=
  ⟨⟨2025,8,1⟩,true,true,true,restitutionPayee src,true,none,some ⟨2024,7,1⟩,
    600000,45000,400000,30000,30100,20000,925,corporateExample,ordinaryObservations,
    (restitutionParts src).head?.getD "",true,false⟩
theorem restitution_rates_and_distinct_payees :
    let income := restitutionExample "19722"
    let fuel := restitutionExample "8407"
    restitutionAuthorized "8407" fuel ∧ !restitutionAuthorized "7157" fuel ∧
    restitutionRate "19722" income = some 925 ∧ restitutionRate "8407" fuel = some 1000 ∧
    (restitutionTerms "19722" income).balance = 245000 ∧
    !(restitutionTerms "19722" {income with satisfiedCents := 645000}).lienMayExtend ∧
    retainedInvestigationCosts income = 20000 := by decide +kernel

def utilityManagedScope : AuditScope := ⟨[],false,[.records,.meters,.equipment],"40174"⟩
def salesManagedScope : AuditScope := ⟨[],false,[.books,.records,.equipment],"7054"⟩
def salesInspectionScope : AuditScope :=
  {salesManagedScope with materials := [.books,.papers,.records,.equipment]}
theorem utility_meter_necessary_for_discount :
    let f := exampleAudit utilityManagedScope
    halfRate utilityManagedScope f ∧
      !halfRate utilityManagedScope {f with offeredForAgencyVerification := [.records,.equipment]} ∧
      !halfRate salesManagedScope f := by decide +kernel
end TaxLaw.StateProcedureLaw
