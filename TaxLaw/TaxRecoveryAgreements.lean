import TaxLaw.CollectionLitigation

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
inductive Change where
  | layoff | demotion | involuntaryTransferClass | involuntaryMoveRequiresResidenceChange
  | timeBaseReduction | newShift | newDayOff | reassignedWithinSameClassAndArea | other
  deriving Repr, DecidableEq, ToJson, FromJson
def displacement (c : Change) (otherFoundToDisplace : Bool) :=
  match c with
  | .newShift | .newDayOff | .reassignedWithinSameClassAndArea => false
  | .other => otherFoundToDisplace
  | _ => true
inductive CollectorKind where
  | privateProvider | otherPerson | irs | state | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure Collector where
  kind : CollectorKind
  stateImposesIncomeOrMeasuredByIncomeTax : Bool
  stateImposesSalesAndUseOrSimilarTax : Bool
  deriving Repr, ToJson, FromJson
def publicPartner (ftb : Bool) (c : Collector) :=
  c.kind == .irs || (c.kind == .state && (if ftb then c.stateImposesIncomeOrMeasuredByIncomeTax
                                           else c.stateImposesSalesAndUseOrSimilarTax))
structure CollectionContract where
  collector : Collector
  servicesProvidedOutsideCalifornia : Bool
  identifiesPossibleDebts : Bool
  collectsTaxInterestAdditionsOrPenalties : Bool
  liabilityPart : String
  delinquent : Bool
  amountCents : Nat
  -- Each affected civil service employee appears once. Include only
  -- changes and offsets legally attributable to the proposed agreement.
  affected : List (Change × Bool)
  compensatingPositions : Nat
  contractEntered : Bool
  specifiedFeeCents : Nat
  feeAddedToDebt : Bool
  boardApprovedLitigationReferral : Bool
  deriving Repr, ToJson, FromJson
def netDisplacement (c : CollectionContract) :=
  (c.affected.filter (fun (event,other) => displacement event other)).length - c.compensatingPositions
def privateContract (src : String) (c : CollectionContract) :=
  c.collector.kind == .privateProvider && c.servicesProvidedOutsideCalifornia &&
    (c.collectsTaxInterestAdditionsOrPenalties || (src == "6830" && c.identifiesPossibleDebts))
def outsideRecovery (src : String) (c : CollectionContract) :=
  if c.feeAddedToDebt && src != "38575" then c.amountCents+c.specifiedFeeCents else c.amountCents
def contractorRows (src : String) (c : CollectionContract) : Plan Effect :=
  let qualifies := privateContract src c
  let active := qualifies && c.contractEntered
  ⟨src,[
    [clause qualifies False (.instruction "May contract with one or more out-of-state service providers and set their rate and manner of compensation."),
     clause active False (.instruction "Provide the information needed to fulfill the agreement."),
     clause active False (.instruction (if src == "38575" then "Exclude compensation from collection against the debtor."
                                 else "May add agreed compensation to the amount sought from the debtor.")),
     clause active False (.cents (outsideRecovery src c))],
    directRow (active && c.collectsTaxInterestAdditionsOrPenalties && c.boardApprovedLitigationReferral)
       "Contractor may refer the debt for litigation by its legal representatives in the board's name."]⟩

def delinquentCollectionContract (src : String) (c : CollectionContract) :=
  let ftb := src != "6835"
  let authorized := if src == "19377" then
     c.collector.kind == .privateProvider || c.collector.kind == .otherPerson
     else publicPartner ftb c.collector
  let part := if ftb then coveredFranchisePart c.liabilityPart else c.liabilityPart == "1"
  c.delinquent && c.amountCents > 0 && netDisplacement c == 0 && authorized && part
def delinquentContractRows (src : String) (c : CollectionContract) : Plan Effect :=
  let eligible := delinquentCollectionContract src c
  let active := eligible && c.contractEntered
  let privateOne := src == "19377"
  let first := [
    clause eligible False (Effect.instruction "May agree to collect delinquent accounts. May set the rate and manner of service payments."),
    clause (active && privateOne) False (.instruction "Exclude consideration paid by FTB from the amount collected from the debtor."),
    clause (active && privateOne) False (.cents c.amountCents)]
  let referral := directRow (active && c.boardApprovedLitigationReferral)
     "Collecting public agency may refer the debt for litigation by its legal representatives in the board's name."
  let count := directRow (netDisplacement c > 0) "Agreement would cause prohibited net displacement of civil service employees."
  ⟨src,if privateOne then [first,count] else [first,referral,count]⟩

structure InboundDebt where
  partner : Collector
  outwardAgreementSection : Option String
  inwardAgreementEntered : Bool
  debtDuePartnerDelinquent : Bool
  referredCents : Option Nat
  boardGaveDebtorWrittenNotice : Bool
  borrowedProvisionPart : String
  inconsistent : Bool
  irrelevant : Bool
  interferesWithPrimaryDuties : Bool
  collectedCents : Nat
  deriving Repr, ToJson, FromJson
def reciprocalPower (ftb : Bool) (d : InboundDebt) :=
  publicPartner ftb d.partner && d.outwardAgreementSection == some (if ftb then "19377.5" else "6835") &&
    d.debtDuePartnerDelinquent
def referredAmount (ftb : Bool) (d : InboundDebt) :=
  if reciprocalPower ftb d && d.inwardAgreementEntered then d.referredCents else none
def collectibleByState (ftb : Bool) (d : InboundDebt) :=
  (referredAmount ftb d).filter fun _ => d.boardGaveDebtorWrittenNotice
def reciprocalRows (src : String) (d : InboundDebt) : Plan Effect :=
  let ftb := src == "19291"
  let referred := (referredAmount ftb d).isSome
  let amount := collectibleByState ftb d
  let part := if ftb then coveredFranchisePart d.borrowedProvisionPart || d.borrowedProvisionPart == "10.7"
              else d.borrowedProvisionPart == "1"
  let process := if ftb then "income tax" else "sales and use tax"
  ⟨src,[
    directRow (reciprocalPower ftb d) "May enter the reciprocal agreement to collect the partner's delinquent debt.",
    [clause amount.isSome False (.instruction ("Final and payable to California. Collect by authorized " ++ process ++
       " procedures including Government Code §7170 ff. liens and CCP §706.070 ff. earnings orders and levies.")),
     clause amount.isSome False (.cents (amount.getD 0)),
     clause (referred && !amount.isSome) False (.instruction "Give written notice to the debtor.")],
    [clause (referred && part) (d.inconsistent || d.irrelevant)
       (.instruction "Apply this provision as incorporated in full.")],
    directRow d.interferesWithPrimaryDuties "Administration must not interfere with the board's primary statutory duties.",
    directRow (referred && d.collectedCents > 0) (if ftb
      then "No payment credit under Part 10, 11 or 32 or Government Code Title 25."
      else "No sales and use tax payment credit under Part 1, 1.5 or 1.6.") ]⟩

def contractExample : CollectionContract :=
  ⟨⟨.privateProvider,false,false⟩,true,true,true,"10",true,1050,[(.newDayOff,false)],0,true,150,true,true⟩
theorem displacement_and_debtor_charge :
    delinquentCollectionContract "19377" contractExample ∧
    delinquentCollectionContract "19377" {contractExample with affected := [(.timeBaseReduction,false)]} = false ∧
    outsideRecovery "38575" contractExample = 1050 ∧ outsideRecovery "19376" contractExample = 1200 :=
  by decide +kernel
def inboundExample : InboundDebt :=
  ⟨⟨.state,true,false⟩,some "19377.5",true,true,some 30000,true,"10.7",false,false,false,0⟩
theorem reciprocal_parts_and_notice :
    collectibleByState true inboundExample = some 30000 ∧
    collectibleByState false inboundExample = none ∧
    collectibleByState true {inboundExample with boardGaveDebtorWrittenNotice := false} = none :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
