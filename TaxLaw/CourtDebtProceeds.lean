import TaxLaw.CourtOrderedReferrals
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
structure CourtCollectionRule where
  implementationByFTBOrController : Bool
  otherwiseWithinAdministrativeRulemaking : Bool
  ayes : Nat
  boardSize : Nat
  deriving Repr, ToJson, FromJson
def boardMajorityForDebt (p : CourtCollectionRule) :=
  p.ayes ≤ p.boardSize && p.ayes*2 > p.boardSize
def courtGuidelineRows (src : String) (p : CourtCollectionRule) : Plan Effect :=
  let requireVote := p.otherwiseWithinAdministrativeRulemaking && !p.implementationByFTBOrController
  ⟨src,[directRow p.implementationByFTBOrController "Government Code Chapter 3.5 does not apply to the program's implementation and administration instruments.",
    directRow requireVote "Subject to subdivision (a), a majority vote of FTB must approve an instrument otherwise subject to Chapter 3.5." ++
      directRow (p.otherwiseWithinAdministrativeRulemaking && boardMajorityForDebt p) "Board approved by majority." ++
      [clause (p.implementationByFTBOrController && p.otherwiseWithinAdministrativeRulemaking &&
        !boardMajorityForDebt p) False (.review "Check the application of the subdivision (a) exception to board approval.")]]⟩
theorem insufficient_board_vote :
    !boardMajorityForDebt ⟨true,true,1,2⟩ ∧ boardMajorityForDebt ⟨true,true,2,3⟩ := by decide +kernel

structure CourtDebtItem where
  originalCountyOrStateFund : String
  contractualDirection : Option String
  referredCents : Nat
  deriving Repr, ToJson, FromJson
structure CourtDistribution where
  -- Debt items for one offender are supplied in approved priority order, if any.
  items : List CourtDebtItem
  paidCents : Nat
  ftbAdministrationCents : Nat
  countyPriority1203_1d : Bool
  restitutionOrderOrFine : Bool
  fiscalStartYear : Nat
  statewideReceiptsCents : Nat
  statewideCostsCents : Nat
  deriving Repr, ToJson, FromJson
structure CourtDebtAllocation where
  route : String
  centsNumerator : Nat
  denominator : Nat
  deriving DecidableEq, Repr, ToJson
inductive DistributionEffect where
  | instruction (rule : String)
  | cents (amount : Nat)
  | recipients (shares : List CourtDebtAllocation)
  | review (question : String)
  deriving DecidableEq, Repr, ToJson
def totalCourtDebt (x : CourtDistribution) := (x.items.map (·.referredCents)).sum
def courtDestination (item : CourtDebtItem) := item.contractualDirection.getD item.originalCountyOrStateFund
def debtPriority (n : Nat) : List CourtDebtItem → List CourtDebtAllocation
  | [] => []
  | item :: tail =>
    ⟨courtDestination item,min n item.referredCents,1⟩ :: debtPriority (n-item.referredCents) tail
def ordinaryCourtAllocation (x : CourtDistribution) : Option (List CourtDebtAllocation) := do
  let debt := totalCourtDebt x
  guard (!x.restitutionOrderOrFine && debt > 0 && x.paidCents ≤ debt && x.ftbAdministrationCents ≤ x.paidCents)
  let net := x.paidCents - x.ftbAdministrationCents
  if x.paidCents < debt && x.countyPriority1203_1d then return debtPriority net x.items
  return x.items.map fun item => ⟨courtDestination item,net*item.referredCents,debt⟩
def courtProceedsRows (src : String) (x : CourtDistribution) : Plan DistributionEffect :=
  let ordinary := !x.restitutionOrderOrFine
  let shares := ordinaryCourtAllocation x
  let statedGoal := x.fiscalStartYear ≥ 2025
  let priority := x.paidCents < totalCourtDebt x && x.countyPriority1203_1d
  let term := fun (b : Bool) (s : String) => [clause b False (DistributionEffect.instruction s)]
  ⟨src,[
    term ordinary "Treasurer deposits in the General Fund Court Collection Account. Controller transfers administration costs to the General Fund and the rest to the designated recipients." ++
      [clause shares.isSome False (.cents x.ftbAdministrationCents),
       clause (ordinary && shares.isNone) False (.review "Reconcile receipts, referred obligations and attributable administration costs."),
       clause (shares.isSome && priority) False (.instruction "Follow the county's established payment priority."),
       clause shares.isSome False (.recipients (shares.getD []))],
    term statedGoal "Legislative cost target of at most 20% of annual program receipts." ++
      term (statedGoal && 5*x.statewideCostsCents > x.statewideReceiptsCents) "Reported annual costs exceed the target.",
    term true "Account continuously appropriated across fiscal years for statutory distributions.",
    term (shares.isSome && !priority) "Shares retain the proportion of each obligation in the sum.",
    term x.restitutionOrderOrFine "Deposit and disburse under State Restitution Fund reimbursement law."]⟩
def courtDistributionCase : CourtDistribution :=
  ⟨[⟨"county",none,20000⟩,⟨"fund",some "contract",10000⟩],18000,3000,false,false,2025,50000000,10000000⟩
theorem court_funds_partial_and_priority :
    let q := courtDistributionCase
    ordinaryCourtAllocation q = some [⟨"county",300000000,30000⟩,⟨"contract",150000000,30000⟩] ∧
    ordinaryCourtAllocation {q with countyPriority1203_1d := true} = some [⟨"county",15000,1⟩,⟨"contract",0,1⟩] ∧
    ordinaryCourtAllocation {q with restitutionOrderOrFine := true} = none := by decide +kernel
end TaxLaw.StateProcedureLaw
