import TaxLaw.WaterScope

namespace TaxLaw.Multistate
open SourceReading Lean

structure ElectionReturn where
  timelyOriginal : Bool
  consistentComputation : Bool
  form : Bool
  acceptedAlternateEvidence : Bool

def madeElection (r : ElectionReturn) :=
  r.timelyOriginal && r.consistentComputation && (r.form || r.acceptedAlternateEvidence)

structure Participant where
  subjectAtElection : Bool
  ownReturn : Option ElectionReturn
  includedGroupReturn : Option ElectionReturn
  itemsOnElectingParentTimelyOriginal : Bool
  itemsOnElectingTimelyOriginalWithBindingSignature : Bool

def votesYes (p : Participant) :=
  p.itemsOnElectingParentTimelyOriginal || p.itemsOnElectingTimelyOriginalWithBindingSignature ||
  match p.ownReturn with
  | some r => madeElection r
  | none => p.includedGroupReturn.any madeElection

def wholeElection (members : List Participant) :=
  members.any Participant.subjectAtElection &&
    members.all (fun p => !p.subjectAtElection || votesYes p)

inductive EdgeState where
  | noElection
  | current (startMonth : Nat)
  | voluntaryEnd (firstOffMonth : Nat)
  deriving Repr, ToJson, DecidableEq

def mayStart (state : EdgeState) (startMonth : Nat) (waiver deemed : Bool) : Bool :=
  match state with
  | .noElection => true
  | .current _ => false
  | .voluntaryEnd m => m + 84 ≤ startMonth || waiver || deemed

def terminate (startMonth firstOffMonth : Nat) (allReturns timelyGrant forStateContract
    contractsThisYear : Bool) : EdgeState :=
  if firstOffMonth ≥ startMonth &&
     (if startMonth+84 ≤ firstOffMonth then allReturns
      else timelyGrant && (!forStateContract || contractsThisYear)) then
     .voluntaryEnd firstOffMonth else .current startMonth

def largestDate (a b x y : Nat) : Nat :=
  if a > b then x else if b > a then y else max x y

/-- Compare component group business assets at net book value, excluding
    members' stock. Inputs describe a single aggregated transaction. -/
def merger (a b : Nat) : EdgeState → EdgeState → EdgeState
  | .current x, .current y => .current (largestDate a b x y)
  | .voluntaryEnd x, .voluntaryEnd y => .voluntaryEnd (largestDate a b x y)
  | x,y => if a > b then x else if b > a then y else .noElection

def electAudit (taxpayerAssetsOn taxpayerAssetsOff firstMonth : Nat)
    (overturned : Bool) : Option EdgeState :=
  if overturned then none
  else some (merger taxpayerAssetsOn taxpayerAssetsOff (.current firstMonth) .noElection)

inductive ElectionEvent where
  | commence (year month : Nat) (state : EdgeState) (members : List Participant) (waiver : Bool)
  | endElection (first off : Nat) (complete grant expatriate sameYear : Bool)
  | newGroup (a b : Nat) (left right : EdgeState)
  | disaffiliateOrBecomeTaxableInGroup (firstMonth : Nat)
  | auditGroup (yes no firstMonth : Nat) (overturned : Bool)

def nextState : ElectionEvent → Option EdgeState
  | .commence y m q group waived =>
    if y < 2003 then none else
      some (if wholeElection group && mayStart q m waived false then .current m else q)
  | .endElection s m every grant expat contracts => some (terminate s m every grant expat contracts)
  | .newGroup a b l r => some (merger a b l r)
  | .disaffiliateOrBecomeTaxableInGroup m => some (.current m)
  | .auditGroup a b s inv => electAudit a b s inv

def currentElection : Article "CA:25113" :=
  ⟨direct (fun x => (nextState x).isSome) nextState⟩

theorem no_automatic_expiry (first off : Nat) (old : first+84 ≤ off) (x y z : Bool) :
    terminate first off false x y z = .current first ∧
    terminate first off true x y z = .voluntaryEnd off := by
  have start : first ≤ off := by omega
  simp [terminate,old,start]

theorem tie_ends (value start : Nat) :
    merger value value (.current start) .noElection = .noElection ∧
    merger value value (.current start) (.voluntaryEnd 0) = .noElection := by simp [merger]

theorem no_early_reentry (m n : Nat) (soon : n < m+84) :
    mayStart (.voluntaryEnd m) n false false = false := by simp [mayStart]; omega

structure Legacy where
  startYear : Nat
  originalContractAllTaxable : Bool
  priorAnnualRenewals : Nat
  noticeDaysBeforeCurrentRenewal : Option Nat
  permission : Bool
  largerNonelectingAcquirerMeasuredByEquity : Bool

def historicContract : Article "CA:25111" :=
  ⟨direct (fun x : Legacy => 1988 ≤ x.startYear && x.startYear < 2003 && x.originalContractAllTaxable)
    (fun x => (84+12*x.priorAnnualRenewals+(if x.noticeDaysBeforeCurrentRenewal.any (· ≥ 90) then 0 else 12),
      x.permission || x.largerNonelectingAcquirerMeasuredByEquity,
      "If still binding in first 2003 tax year use §25113 retaining start date"))⟩

structure LegacyTransition where
  contractInEffectDecember1993 : Bool
  firstDayFirstTaxYearBeginningIn1994 : Nat
  groupMixedTaxYears : Bool
  firstDayAllMembersFinishedSpanningYear : Nat
  applying25115 : Bool

def contractRescission : Article "CA:25111.1" :=
  ⟨direct LegacyTransition.contractInEffectDecember1993
    (fun x => if x.groupMixedTaxYears && !x.applying25115 then
      max x.firstDayFirstTaxYearBeginningIn1994 x.firstDayAllMembersFinishedSpanningYear
      else x.firstDayFirstTaxYearBeginningIn1994)⟩

end TaxLaw.Multistate
