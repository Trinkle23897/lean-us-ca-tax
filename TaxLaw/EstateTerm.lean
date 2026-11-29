import TaxLaw.TrustPowers

namespace TaxLaw.TrustIncome
open Lean SourceReading
open California (Date)

def calendar : Article "US:644" := ⟨direct (fun e : Bool × Bool => !e.1 && !e.2)
  (fun _ => "calendarYearForSeparateNonexemptTrust")⟩

structure RelatedEstate where
  atDeath676OwnedDirectly : Bool
  timelyBothOrSoleTrustee8855 : Bool
  form706Required : Bool
  death : Date
  finalDetermination : Option Date
  fullyDistributed : Option Date
  day : Date
  deriving Repr, FromJson, ToJson

def statutory (x : RelatedEstate) : Option Date :=
  if x.form706Required then x.finalDetermination.map (fun n => ISO.afterMonths n 6)
  else some (ISO.afterMonths x.death 24)

/-- Reg. §1.645-1(f), IRS Form 1041, election period. If a
    required determination is still pending as of the test date,
    the time limit cannot yet have expired. -/
def cutoff (x : RelatedEstate) :=
  (statutory x).map (fun d => max (ISO.afterMonths x.death 24).stamp d.stamp)
def electionLive (x : RelatedEstate) :=
  x.atDeath676OwnedDirectly && x.timelyBothOrSoleTrustee8855 &&
    x.day.stamp ≥ x.death.stamp && !(cutoff x).any (fun n => n ≤ x.day.stamp) &&
    !x.fullyDistributed.any (fun d => d.stamp < x.day.stamp)

def chronological (x : RelatedEstate) :=
  x.death.valid && (ISO.afterMonths x.death 24).valid && x.day.valid &&
  !x.finalDetermination.any (fun d => !d.valid || !x.form706Required ||
    d.stamp < x.death.stamp || !(ISO.afterMonths d 6).valid) &&
    !x.fullyDistributed.any (fun d => !d.valid || d.stamp < x.death.stamp)

def unionRule := direct chronological electionLive
def combineUS : Article "US:645" := ⟨unionRule⟩
def combineCA : Article "CA:17751" := ⟨unionRule⟩

structure Cutoff where
  statutoryStamp : Option Nat
  regulatoryStamp : Option Nat
  distributionStamp : Option Nat
  treatedAsEstate : Bool
  deriving DecidableEq, Repr, ToJson
def examine (x : RelatedEstate) : Except String Cutoff := do
  if !chronological x || !x.day.valid2025 then throw "Verify elections, §676 status, estate filing and end dates"
  return ⟨(statutory x).map Date.stamp,cutoff x,x.fullyDistributed.map Date.stamp,electionLive x⟩
def firstEstate (day : Nat) : RelatedEstate :=
  ⟨true,true,true,⟨2023,5,10⟩,some ⟨2024,8,1⟩,none,⟨2025,5,day⟩⟩

theorem later_date :
    (examine (firstEstate 9)).toOption = some ⟨some 20250201,some 20250510,none,true⟩ ∧
    electionLive (firstEstate 10) = false := by decide +kernel

def divorce : Article "CA:17737" :=
  ⟨direct (fun x : Nat × Bool × Bool => x.1 < 20260101 && x.2.1 && !x.2.2)
    (fun _ => "payeeAsBeneficiaryUnderFormer682")⟩

inductive Recipient where | estate | onDeath | distributee | transferSale
  deriving DecidableEq
structure Right where
  notReportedOnDeath : Bool
  recipient : Recipient
  received : Nat
  dispositionFMV : Nat
  estateTaxAttributableToNetIRD : Nat
  valueIncludedHere : Nat
  valueAllIRD : Nat

def incomeOfDecedent (x : Right) :=
  let n := if x.recipient == .transferSale then max x.received x.dispositionFMV else x.received
  (x.recipient,n,DRD.ratio (min (min n x.valueIncludedHere) x.valueAllIRD) x.valueAllIRD
    x.estateTaxAttributableToNetIRD)
def whenReceived : Article "US:691" := ⟨direct Right.notReportedOnDeath incomeOfDecedent⟩

inductive Victim where
  | combat (firstYear : Nat) | employedAction (injuryYear : Nat)
  | specified (injuryYear : Nat)
structure Relief where
  person : Victim
  year : Nat
  deathYear : Nat
  totalForgivenToSpecified : Nat
  ineligiblePriorTaxStillUnpaid : Nat

def firstWas : Victim → Nat
  | .combat y => y
  | .employedAction y | .specified y => y-1
def extra (x : Relief) :=
  match x.person with
  | .specified _ => if x.year == x.deathYear then 10000-x.totalForgivenToSpecified else 0
  | _ => 0
def unpaidAlso (x : Relief) :=
  match x.person with
  | .combat y => if x.year < y then x.ineligiblePriorTaxStillUnpaid else 0
  | _ => 0

def forgiven : Article "US:692" := ⟨direct (fun x => decide (x.year ≤ x.deathYear))
  (fun x => (decide (x.year ≥ firstWas x.person),extra x,unpaidAlso x))⟩

theorem special_minimum (x : Relief) (n : Nat) (v : x.person = .specified n) (k : x.year = x.deathYear) :
    extra x+x.totalForgivenToSpecified = max 10000 x.totalForgivenToSpecified := by
  simp [extra,v,k]; omega

end TaxLaw.TrustIncome
