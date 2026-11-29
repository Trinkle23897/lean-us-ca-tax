import TaxLaw.MACRS

namespace TaxLaw.Machine
open SourceReading

inductive Owner where
  | direct | lifeTenantRemainder | trust (instrumentShareBP : Option Nat) (incomeShareBP : Nat)
  | estate (incomeShareBP : Nat)

structure Allocation where
  owner : Owner
  usedInBusinessOrHeldToProduceIncome : Bool
  totalAdjustedBasis : Nat
  allowance : Nat

def toOthers (x : Allocation) :=
  let ratio := match x.owner with
    | .direct | .lifeTenantRemainder => 0
    | .trust direction pct => direction.getD pct
    | .estate pct => pct
  min x.allowance ((x.allowance*ratio+5000)/10000)

def share (x : Allocation) := (x.allowance-toOthers x,toOthers x)
theorem share_conserved (x : Allocation) :
    (share x).1 + (share x).2 = x.allowance := by
  have h : toOthers x ≤ x.allowance := Nat.min_le_left _ _
  unfold share; omega

def reasonable : Article "US:167" :=
  ⟨direct (fun x => x.usedInBusinessOrHeldToProduceIncome && x.allowance ≤ x.totalAdjustedBasis) share⟩
def trustAllocation : Article "CA:24354" := ⟨direct (fun x => x.usedInBusinessOrHeldToProduceIncome &&
  match x.owner with | .lifeTenantRemainder | .trust .. => true | _ => false) share⟩

/-- §167(c) and §24353(b). No part of purchased property basis
    allocated to the leasehold solely because the property is leased. -/
def leased : Article "CA:24353" :=
  ⟨direct (fun x : Allocation => x.usedInBusinessOrHeldToProduceIncome)
    (fun x => (x.totalAdjustedBasis,0))⟩

structure Vines where
  replacedInCaliforniaVineyard : Bool
  year : Nat
  causedByPhylloxera : Bool
  causedByPierce : Bool
  writtenIndependentCertificate : Bool
  ads : Bool
  election263A : Bool

def vineyard (x : Vines) := x.replacedInCaliforniaVineyard && x.writtenIndependentCertificate &&
  ((x.causedByPhylloxera && x.year ≥ 1992) || (x.causedByPierce && x.year ≥ 1997))

inductive IndividualMethod where
  | vines (v : Vines)
  | allowance168K (federalAmount : Nat)

def personalLife : Article "CA:17250" := ⟨direct (fun z : IndividualMethod => match z with
    | .vines v => vineyard v | _ => true)
  (fun z => match z with
    | .vines v => if v.ads then 10 else 5 | .allowance168K _ => 0)⟩
def companyLife : Article "CA:24349" :=
  ⟨direct vineyard (fun v => if v.ads && v.election263A then 10 else 5)⟩

def alaska : Article "CA:24355.3" :=
  ⟨direct (fun qualifies168i16 : Bool => qualifies168i16) (fun _ => 7)⟩
def rentToOwn : Article "CA:24355.4" :=
  ⟨direct (fun qualifies168i14 : Bool => qualifies168i14) (fun _ => 4)⟩

structure Work where
  depreciableTangible : Bool
  years : Nat
  constructionCompletedAfter1958 : Bool
  portionBuiltAfter1958 : Nat
  purchasedOriginalUseAndAcquisitionAfter1958 : Bool
  basis : Nat

def acceleratedPart (w : Work) :=
  if !w.depreciableTangible || w.years < 3 then 0
  else if w.purchasedOriginalUseAndAcquisitionAfter1958 then w.basis
  else if w.constructionCompletedAfter1958 then min w.basis w.portionBuiltAfter1958 else 0

def dbMethods : Article "CA:24350" := ⟨direct (fun _ => true) acceleratedPart⟩

structure Building where
  /-- Domestic §1250 property acquired after 1970 with no transition issue. -/
  newBuilding : Bool
  usefulLife : Nat
  grossImputingOwnerUse : Nat
  fromDwellings : Nat

def residential (x : Building) := x.fromDwellings*5 ≥ x.grossImputingOwnerUse*4
def multiplier (x : Building) : Option Nat :=
  let housing := x.fromDwellings*5 ≥ x.grossImputingOwnerUse*4
  if x.newBuilding then some (if housing then 200 else 150)
  else if housing ∧ x.usefulLife ≥ 20 then some 125 else none

theorem used_twenty (x : Building) (used : x.newBuilding = false) :
    multiplier x = some 125 ↔ residential x ∧ x.usefulLife ≥ 20 := by
  simp [multiplier,used,residential]

def realLimit : Article "CA:24354.1" :=
  ⟨direct (fun x => x.fromDwellings ≤ x.grossImputingOwnerUse &&
    x.grossImputingOwnerUse > 0 && x.usefulLife ≥ 3) multiplier⟩

structure Modification where
  writtenLifeAndRateAgreement : Bool
  initiatorEstablishedNewCircumstances : Bool
  writtenRegisteredOrCertifiedNoticeYear : Option Nat
  year : Nat

def binds (x : Modification) := !(x.initiatorEstablishedNewCircumstances &&
  x.writtenRegisteredOrCertifiedNoticeYear.any (· ≤ x.year))

theorem no_retroactive_change (x : Modification) (n : Nat)
    (notice : x.writtenRegisteredOrCertifiedNoticeYear = some n) (old : x.year < n) :
    binds x = true := by simp [binds,notice,Nat.not_le.mpr old]

def agreed : Article "CA:24351" := ⟨direct Modification.writtenLifeAndRateAgreement binds⟩

def switchSL : Article "CA:24352" := ⟨direct
  (fun x : Bool × Bool => x.1 && !x.2) (fun _ => "electChangeDBtoStraightLineUnderRegulations")⟩

structure Salvage where
  depreciablePersonalOtherThanLivestock : Bool
  life : Nat
  basisAtDetermination : Nat
  salvage : Nat
  reduction : Nat

def salvageElection : Article "CA:24352.5" := ⟨direct
  (fun x : Salvage => x.depreciablePersonalOtherThanLivestock && x.life ≥ 3 &&
    x.reduction*10 ≤ x.basisAtDetermination)
  (fun x => x.salvage-x.reduction)⟩

inductive ForecastSection where
  | interest | procedure | distribution | participations | geological
def personalForecast : Article "CA:17250.5" := ⟨direct (fun _ : ForecastSection => true)
  (fun k => match k with
    | .interest => some "19521" | .procedure => some "Part 10.2 except §19136"
    | _ => none)⟩
def oldVehicle : Article "CA:17256" :=
  ⟨direct (fun amountUnder179A : Nat => amountUnder179A > 0) (fun _ => 0)⟩

end TaxLaw.Machine
