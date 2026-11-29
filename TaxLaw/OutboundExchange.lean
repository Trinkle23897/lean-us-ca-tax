import TaxLaw.SpinOff

namespace TaxLaw.Reorg
open Lean SourceReading

inductive TransferClass where
  | tangible (meetsOldActiveBusinessException : Bool) (exceptionDoesNotShelter : Nat)
  | foreignPartyStock (allowedByRegulations special361ConditionsSatisfied : Bool)
  | deemedRoyalty351or361 (incomeForUseOrDisposition : Nat)
  | regulatoryException
  deriving Repr, ToJson, FromJson

structure ForeignTransfer where
  subjectUSPersonAndForeignCompany : Bool
  exchange332351354356361 : Bool
  capitalContributionVoteAfter318BP : Option Nat
  special361 : Bool
  kind : TransferClass
  market : Nat
  basis : Nat
  deriving Repr, FromJson, ToJson

def treatedAsExchange (x : ForeignTransfer) :=
  x.exchange332351354356361 || x.capitalContributionVoteAfter318BP.any (· ≥ 8000)

def gains (state : Bool) (x : ForeignTransfer) : Nat × Nat :=
  let excess := x.market-x.basis
  match x.kind with
  | .tangible meets excepted => (if state && meets then min excess excepted else excess,0)
  | .foreignPartyStock ok special => (if ok && (!x.special361 || special) then 0 else excess,0)
  | .deemedRoyalty351or361 n => (0,n)
  | .regulatoryException => (0,0)

def crossBorder (state : Bool) := direct
  (fun x : ForeignTransfer => x.subjectUSPersonAndForeignCompany && treatedAsExchange x) (gains state)
def foreignShip : Article "US:367" := ⟨crossBorder false⟩
def oldIndividual : Article "CA:17321.1" := ⟨crossBorder true⟩
def oldCorporate : Article "CA:24454.1" := ⟨crossBorder true⟩

theorem business_outside (x : ForeignTransfer) (caseActive : x.kind = .tangible true 0) :
    gains false x = (x.market-x.basis,0) ∧ gains true x = (0,0) := by simp [gains,caseActive]

inductive Reporting where
  | foreignCorporationNotExcluded
  | foreignPartnership (aggregateIncludingRelated : Nat) (ownerAfterBP : Nat)
  | otherCoveredDistribution
  deriving Repr, FromJson, ToJson

def covered : Reporting → Bool
  | .foreignPartnership amount bp => bp ≥ 1000 || amount > 100000
  | _ => true

structure Filing where
  amount : Nat
  cost : Nat
  scope : Reporting
  compliant : Bool
  reasonableCauseWithoutWillfulNeglect : Bool
  intentionalDisregard : Bool

def enforcement (z : Filing) :=
  if !covered z.scope || z.compliant || z.reasonableCauseWithoutWillfulNeglect then (0,0)
  else
    let cents := z.amount*10
    let income := match z.scope with | .foreignPartnership .. => z.amount-z.cost | _ => 0
    (if z.intentionalDisregard then cents else min 10000000 cents,income)

def submit : Article "US:6038B" := ⟨direct (fun c => covered c.scope) enforcement⟩

theorem relieved (x : Filing) (h : x.reasonableCauseWithoutWillfulNeglect) :
    enforcement x = (0,0) := by simp [enforcement,h]

structure Offshore where
  firm : Corp.Corporation2025
  transfer : ForeignTransfer
  properlyReported : Bool
  reasonableCauseWithoutWillfulNeglect : Bool
  intentionalDisregard : Bool
  /-- Form 926 required. Tangible domestic corporate asset
      transfer otherwise §351, no further recognition.
      The group, fixed source allocation, FTCs and possible non-
      recognition on the older state basis independently confirmed. -/
  isolatedActiveAssetAndAllUSCAEffectsAdjudicated : Bool
  deriving Repr, FromJson, ToJson

structure Outcome where
  usGain : Nat
  stateGain : Nat
  reportRequired926 : Bool
  separatePenaltyCents : Nat
  company : Corp.Both
  deriving Repr, ToJson

def move (x : Offshore) : Except String Outcome := do
  let t := x.transfer
  let .tangible _ residual := t.kind | throw "Review CFC stock, intangibles and foreign entity reporting"
  if !x.isolatedActiveAssetAndAllUSCAEffectsAdjudicated || !Payout.commonC x.firm ||
     !t.subjectUSPersonAndForeignCompany || !treatedAsExchange t || t.special361 ||
     t.capitalContributionVoteAfter318BP.any (· > 10000) || residual > t.market-t.basis ||
     (x.intentionalDisregard && (x.reasonableCauseWithoutWillfulNeglect || x.properlyReported)) then
    throw "Review §367 qualifications, active-business exception, reporting, and other outbound effects"
  let g := (gains false t).1
  let s := (gains true t).1
  let z := Filing.mk t.market t.basis .foreignCorporationNotExcluded x.properlyReported
    x.reasonableCauseWithoutWillfulNeglect x.intentionalDisregard
  let company ← Corp.calculate (Payout.gainCompany x.firm g s)
  return ⟨g,s,true,(enforcement z).1,company⟩

def exportAsset (operating : Bool) (satisfied := true) : Offshore :=
  ⟨Cases.company,⟨true,true,none,false,.tangible operating 0,1250000,1050000⟩,
   satisfied,false,false,true⟩

end TaxLaw.Reorg
