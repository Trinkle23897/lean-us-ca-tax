import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalSale
import TaxLaw.CheckFederalEnergyCosts

namespace TaxLaw.CheckFederalSecurityAccounts
open Lean StatutoryCheck

open California (Date)
open CheckFederalSale (Basis)

inductive FundType where
  | management | unitTrust (singleIssuerAssets permittedReinvestmentOnly : Bool)
  | none
  deriving Repr, ToJson, FromJson

structure Fund where
  domestic : Bool
  personalHolding542 : Bool
  meets851b : Bool
  registeredAllYearAs : FundType
  deriving Repr, ToJson, FromJson

def regulated (f : Fund) :=
  f.domestic && !f.personalHolding542 && f.meets851b &&
    match f.registeredAllYearAs with
    | .management => true
    | .unitTrust single limited => single && limited
    | .none => false

structure Plan where
  dateAcquiredOrEnteredPlan : Date
  written : Bool
  acquiredUnderOrDividendsSubjectTo : Bool
  identicalStockOrPermittedSuccessor : Bool
  minimumEveryDividendBps : Nat
  deriving Repr, ToJson, FromJson

def enrolled (d : Plan) :=
  d.written && d.acquiredUnderOrDividendsSubjectTo && d.identicalStockOrPermittedSuccessor &&
    1000 ≤ d.minimumEveryDividendBps && d.minimumEveryDividendBps ≤ 10000

inductive Security where
  | stock (fund : Option Fund)
  | digital
  | otherSpecified (laterDateIfPrescribed : Option Date)
  deriving Repr, ToJson, FromJson

def isStock : Security → Bool
  | .stock _ => true
  | _ => false

def digital : Security → Bool
  | .digital => true
  | _ => false

def company : Security → Bool
  | .stock f => f.any regulated
  | _ => false

inductive Average where
  | noAverage | brokerDefault | taxpayerWrittenSelection
  | noncoveredReturnElection (byDueDateWithExtensions : Bool)
  deriving Repr, DecidableEq, ToJson, FromJson

structure SingleAccount where
  pool : Nat
  institutionRecordsElection : Bool
  institutionIsNomineeBroker : Bool
  accurateBasisKnown : Bool
  presentAtElectionOrLaterCovered : Bool
  taxpayerNotifiedIncludingCoveredStatus : Bool
  deriving Repr, ToJson, FromJson

-- All account, ownership, custodian, security, order and lot IDs
-- are synthetic equality keys. Quantity uses one common share scale.
structure Lot where
  id : Nat
  owner : Nat
  custodian : Nat
  account : Nat
  identicalSecurity : Nat
  acquired : Date
  timeOrderWithinDay : Nat
  units : Nat
  basisBeforeSale : Basis
  custodianOrAgentHolds : Bool
  nomineeBroker : Bool
  coveredUnder6045gAndRegulations : Bool
  currentPlan : Option Plan
  election : Average
  singleAccount : Option SingleAccount
  -- Present if all same-day executions received one confirmation
  -- with aggregate or average price and no timely actual-cost notice.
  aggregateTrade : Option Nat
  -- Gift after 1920 with adjusted donor basis above FMV. Omit where
  -- shares are from a subsequent dividend or capital gain distribution.
  lossGiftFmvAndWrittenFmvConsent : Option (Nat × Bool)
  deriving Repr, ToJson, FromJson

def plan (s : Security) (l : Lot) := isStock s && l.currentPlan.any enrolled

def poolElection (s : Security) (l : Lot) : Option Nat :=
  l.singleAccount.bind fun e =>
    if (company s || plan s l) && l.custodianOrAgentHolds &&
      (l.election == .taxpayerWrittenSelection || l.election == .noncoveredReturnElection true) &&
      (l.nomineeBroker == e.institutionIsNomineeBroker) &&
      e.accurateBasisKnown && e.institutionRecordsElection && e.presentAtElectionOrLaterCovered then
      some e.pool else none

def canAverage (s : Security) (l : Lot) :=
  l.custodianOrAgentHolds && (company s || (plan s l &&
    (l.currentPlan.any (fun p => p.dateAcquiredOrEnteredPlan.year > 2010) ||
      (poolElection s l).isSome)))

def accountDate (s : Security) (l : Lot) :=
  match s with
  | .stock _ => if canAverage s l then 20120101 else 20110101
  | .digital => 20230101
  | .otherSpecified other => max 20130101 ((other.map Date.stamp).getD 0)

def covered (s : Security) (l : Lot) :=
  (poolElection s l).isSome || l.coveredUnder6045gAndRegulations

def averaging (s : Security) (l : Lot) :=
  canAverage s l &&
    match l.election with
    | .noAverage => false
    | .taxpayerWrittenSelection => covered s l
    | .noncoveredReturnElection timely => timely && !l.coveredUnder6045gAndRegulations
    | .brokerDefault => l.nomineeBroker && 2012 ≤ l.acquired.year

def sharesAccount (s : Security) (a b : Lot) :=
  a.owner == b.owner && a.custodian == b.custodian &&
  a.identicalSecurity == b.identicalSecurity && plan s a == plan s b &&
    match poolElection s a,poolElection s b with
    | some u,some v => u == v
    | none,none => a.account == b.account &&
        (!(canAverage s a || canAverage s b) ||
          (canAverage s a && canAverage s b &&
            (decide (a.acquired.year < 2012) == decide (b.acquired.year < 2012)) &&
            lcovered a == lcovered b))
    | _,_ => false
  where lcovered (q : Lot) := q.coveredUnder6045gAndRegulations

def pooled (s : Security) (a b : Lot) : Prop :=
  a.owner = b.owner ∧ a.custodian = b.custodian ∧
    plan s a = plan s b ∧ a.identicalSecurity = b.identicalSecurity ∧
    ((∃ id, poolElection s a = some id ∧ poolElection s b = some id) ∨
     (poolElection s a = none ∧ poolElection s b = none ∧ a.account = b.account ∧
       canAverage s a = canAverage s b ∧
       (canAverage s a → (2012 ≤ a.acquired.year ↔ 2012 ≤ b.acquired.year) ∧
        a.coveredUnder6045gAndRegulations = b.coveredUnder6045gAndRegulations)))

theorem accounts_separate_unless_elected (s : Security) (a b : Lot) :
    sharesAccount s a b = true ↔ pooled s a b := by
  unfold sharesAccount pooled
  cases poolElection s a <;> cases poolElection s b <;> simp [sharesAccount.lcovered] <;> grind

theorem another_owner_never_pooled (s : Security) (a b : Lot) (diff : a.owner ≠ b.owner) :
    sharesAccount s a b = false := by simp [sharesAccount,diff]

def unnotified (s : Security) (l : Lot) :=
  (poolElection s l).isSome &&
    !l.singleAccount.any SingleAccount.taxpayerNotifiedIncludingCoveredStatus

end TaxLaw.CheckFederalSecurityAccounts
