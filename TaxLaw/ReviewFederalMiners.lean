import TaxLaw.ReviewFederalBasics
import TaxLaw.MinerHealthAccounts

namespace TaxLaw.ReviewFederal
open Lean ReviewEvidence CodeConstructionLaw
open California (Date)

open AgencyFunds (Relation related PlanCheck classifyPlan)
open BusinessCreditsLaw (survivorBill)

structure CoalRelationship where
  ceasedBusinessOn : Option Date
  immediatelyBeforeCessation : Option Relation
  july20_1992 : Option Relation
  nowSuccessorToSpecifiedPerson : Bool
  deriving Repr, ToJson, FromJson

def relationshipSnapshot (x : CoalRelationship) : Option Relation :=
  if !x.ceasedBusinessOn.all Date.valid then none
  else
    let historical := if x.ceasedBusinessOn.any (fun d => d.stamp ≤ 19920720)
      then x.immediatelyBeforeCessation else x.july20_1992
    historical.map (fun r =>
      {r with succeededToSpecifiedPerson := r.succeededToSpecifiedPerson || x.nowSuccessorToSpecifiedPerson})

def relationshipExample : CoalRelationship :=
  ⟨some ⟨1992,7,19⟩,some survivorBill.relation,some ⟨false,false,true,true,false,false⟩,false⟩
def minerRelationship : Rule :=
  follow "Operator cessation, §52 affiliation, venture and successor facts at the two reference times"
    (fun x => withFact "Relationship on July 20, 1992 or immediately before earlier cessation"
      (relationshipSnapshot x) fun r => [test "Related person" (related r)]) relationshipExample

theorem business_cessation_changes_snapshot :
    (relationshipSnapshot relationshipExample).map related = some true ∧
    (relationshipSnapshot {relationshipExample with ceasedBusinessOn := some ⟨1992,7,21⟩}).map related =
      some false ∧
    (relationshipSnapshot {relationshipExample with immediatelyBeforeCessation := none}).map related = none :=
  by decide +kernel

structure PriorSpending where
  totalCents : Nat
  administrationCents : Nat
  deriving Repr, ToJson, FromJson

structure PremiumAccounts where
  health : PriorSpending
  death : PriorSpending
  unassigned : PriorSpending
  administrationThisYearCents : Nat
  deriving Repr, ToJson, FromJson

def nonAdministration (x : PriorSpending) := x.totalCents-x.administrationCents

def allocation (x : PremiumAccounts) : Option (List Nat × Nat) := do
  let accounts := [x.health,x.death,x.unassigned]
  guard (accounts.all (fun a => a.administrationCents ≤ a.totalCents))
  let amounts := accounts.map nonAdministration
  guard (0 < amounts.sum || x.administrationThisYearCents == 0)
  return (amounts.map (fun spent => x.administrationThisYearCents*spent),max 1 amounts.sum)

def allocationsExample : PremiumAccounts := ⟨⟨800,200⟩,⟨310,10⟩,⟨100,0⟩,555⟩
def premiumAllocation : Rule :=
  follow "Prior-year total and administrative costs for each account and this year's administration"
    (fun x => withFact "Expenditures net of administration and a nonzero allocation basis"
      (allocation x) fun (costs,total) =>
        [give (.duty "Allocate in order to health, death and unassigned accounts in fractional cents")] ++
        costs.map (fun n : Nat => give (.ratio n total))) allocationsExample

theorem only_nonadministrative_spending_counts :
    allocation allocationsExample = some ([333000,166500,55500],1000) ∧
    allocation {allocationsExample with health := ⟨900,300⟩} = allocation allocationsExample :=
  by decide +kernel

structure PremiumDispute where
  civilSuitAgainstAnotherPerson : Bool
  responsibilityForAssignedPremium : Bool
  priorCommissionerDecision : Bool
  deriving Repr, ToJson, FromJson

def reservedAction (x : PremiumDispute) := x.civilSuitAgainstAnotherPerson && x.responsibilityForAssignedPremium

def premiumCivilSuit : Rule := follow "Separate claim, opposing party and issue of premium responsibility"
  (fun x => [whenTrue (reservedAction x)
    (.right "§9706 preserves a separate civil action notwithstanding any Commissioner decision")])
  ⟨true,true,true⟩

theorem decision_cannot_extinguish_separate_action (x : PremiumDispute) :
    reservedAction {x with priorCommissionerDecision := true} = reservedAction x := rfl

def benefitsElsewhere (plan : PlanCheck) (formerEmployeeOrEligibleBeneficiary coalWageAgreement : Bool) :=
  (classifyPlan plan).toOption.map fun a => formerEmployeeOrEligibleBeneficiary && coalWageAgreement &&
    !(a.combinedHealth || a.combinedDeath || a.employerDuty || a.alternative1992)

def otherMinerBenefits : Rule :=
  follow "Last signatory operator's former employee or beneficiary, coal wage agreement and chapter coverage"
    (fun (plan,f,w) => withFact "Historical eligibility and current chapter coverage"
      (benefitsElsewhere plan f w) fun b =>
      [whenTrue b (.duty "Determine existence, level and duration solely by bargaining, lawful unilateral action or other law")])
    (AgencyFunds.retire 10 1,true,true)

theorem uncovered_former_employee :
    benefitsElsewhere (AgencyFunds.retire 9 30) true true = some false ∧
    benefitsElsewhere (AgencyFunds.retire 10 1) true true = some true := by decide +kernel

inductive CoalObligation where
  | chapter99 | surfaceMining402h5Bii | other
  deriving Repr, ToJson, FromJson, DecidableEq

inductive Plaintiff1451 where
  | planFiduciary | employer | participant | beneficiary | bargainingOrganization | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure ClaimForPayment where
  source : CoalObligation
  plaintiff : Plaintiff1451
  impairedPartyOrRepresentedWorker : Bool
  defendantTreasuryLaborOrPBGC : Bool
  collectingPayment : Bool
  employerDelinquent : Bool
  arose : Date
  firstActualOrImputedKnowledge : Date
  fraudOrConcealmentDiscovered : Option Date
  brought : Date
  deriving Repr, ToJson, FromJson

def collectionLimit (x : ClaimForPayment) : Option Date := do
  guard (x.arose.valid && x.firstActualOrImputedKnowledge.valid &&
    x.fraudOrConcealmentDiscovered.all Date.valid && x.brought.valid)
  match x.fraudOrConcealmentDiscovered with
  | some d => return Procedure.months d 72
  | none => return Remedy.laterDate (Procedure.months x.arose 72) (Procedure.months x.firstActualOrImputedKnowledge 36)

def premiumSuitTerms (x : ClaimForPayment) : Findings :=
  if x.source == .other then [whenTrue false (.reference "29 USC 1451")]
  else withFact "Accrual, first knowledge, discovery and action dates" (collectionLimit x) fun last =>
    let party := x.plaintiff != .other && x.impairedPartyOrRepresentedWorker && !x.defendantTreasuryLaborOrPBGC
    let suit := party && x.arose.stamp ≤ x.brought.stamp && x.brought.stamp ≤ last.stamp
    [give (.date last),test "Party and statutory limitation tests" suit,
     whenTrue suit (.right "Sue in federal district where plan administered or defendant resides or does business"),
     whenTrue (suit && x.collectingPayment && x.plaintiff == .planFiduciary)
       (.right "Concurrent jurisdiction in a competent State court"),
     whenTrue (suit && x.collectingPayment && x.employerDelinquent)
       (.duty "Treat employer default as delinquent contribution under 29 USC §1145"),
     whenTrue suit (.duty "Serve complaint on PBGC by certified mail. PBGC may intervene"),
     whenTrue suit (.right "Court may award costs and expenses including reasonable attorney fees to prevailing party")]

def coalAction : ClaimForPayment :=
  ⟨.chapter99,.planFiduciary,true,false,true,true,⟨2018,1,2⟩,⟨2022,6,2⟩,none,⟨2025,6,2⟩⟩
def collectCoalPayments : Rule :=
  follow "Chapter 99 or specified mining-law obligation, parties and dates" premiumSuitTerms coalAction

theorem late_discovery_changes_deadline :
    collectionLimit coalAction = some ⟨2025,6,2⟩ ∧
    collectionLimit {coalAction with firstActualOrImputedKnowledge := ⟨2018,2,1⟩} = some ⟨2024,1,2⟩ ∧
    collectionLimit {coalAction with fraudOrConcealmentDiscovered := some ⟨2022,6,2⟩} =
      some ⟨2028,6,2⟩ := by decide +kernel

end TaxLaw.ReviewFederal
