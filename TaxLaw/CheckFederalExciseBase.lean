import TaxLaw.StatutoryCheck

namespace TaxLaw.CheckFederalExciseBase
open Lean StatutoryCheck

structure Harbor where
  foreignEntry : Bool
  valueDollars : Nat
  alternativeRegulatoryAssessmentTime : Bool
  deriving Repr, ToJson, FromJson

def harbor (x : Harbor) : Outcome (Bool × Bool × Nat) :=
  .ordinary (x.foreignEntry,!x.alternativeRegulatoryAssessmentTime,x.valueDollars * 125)

def harborLaw (x : Harbor) (y : Outcome (Bool × Bool × Nat)) :=
  ∃ v : Nat, 800*v = 100000*x.valueDollars ∧
     y = .ordinary (x.foreignEntry,decide (¬x.alternativeRegulatoryAssessmentTime),v)

theorem harbor_agrees (x : Harbor) (y : Outcome (Bool × Bool × Nat)) :
    harbor x = y ↔ harborLaw x y := by
  have h (v : Nat) : 800*v = 100000*x.valueDollars ↔ v = x.valueDollars*125 := by omega
  simp [harbor,harborLaw,h]; grind

def harborRule := rule harborLaw harbor harbor_agrees ⟨true,180000,false⟩

structure Voyage where
  commercial : Bool
  governmentExempt : Bool
  betweenTwoUSPorts : Bool
  minutes : Nat
  accommodationSpaces : Nat
  operatorGamblingBeyondUSWaters : Bool
  initialUSEmbarkationsOrDisembarkations : Nat
  deriving Repr, ToJson, FromJson

def voyage (x : Voyage) : Outcome (Nat × Nat) :=
  let exempt := x.governmentExempt || (x.betweenTwoUSPorts && x.accommodationSpaces > 16 && x.minutes < 720)
  let overnight := x.minutes > 1440 && x.accommodationSpaces > 16
  let passengers := if x.commercial && !exempt && (overnight || x.operatorGamblingBeyondUSWaters)
    then x.initialUSEmbarkationsOrDisembarkations else 0
  .ordinary (passengers,3*passengers)

def voyageLaw (x : Voyage) (y : Outcome (Nat × Nat)) :=
  if x.commercial ∧ ¬x.governmentExempt ∧ (¬x.betweenTwoUSPorts ∨ x.accommodationSpaces ≤ 16 ∨ 720 ≤ x.minutes) ∧
      (x.operatorGamblingBeyondUSWaters ∨ (17 ≤ x.accommodationSpaces ∧ 1441 ≤ x.minutes)) then
    y = .ordinary (x.initialUSEmbarkationsOrDisembarkations,x.initialUSEmbarkationsOrDisembarkations*3)
  else y = .ordinary (0,0)

theorem voyage_agrees (x : Voyage) (y : Outcome (Nat × Nat)) :
    voyage x = y ↔ voyageLaw x y := by
  simp [voyage,voyageLaw]; grind

def voyageRule := rule voyageLaw voyage voyage_agrees ⟨true,false,true,1441,17,false,15⟩

structure CoverOver where
  eligibleProofGallons : Nat
  otherwiseCreditableCents : Nat
  deriving Repr, ToJson, FromJson

def coverOver (x : CoverOver) : Outcome (Nat × Nat) :=
  let ceiling := x.eligibleProofGallons * min 1050 1350
  .ordinary (ceiling, min ceiling x.otherwiseCreditableCents)

def coverOverLaw (x : CoverOver) (y : Outcome (Nat × Nat)) :=
  let cap := 1050*x.eligibleProofGallons
  y = .ordinary (cap, x.otherwiseCreditableCents - (x.otherwiseCreditableCents-cap))

theorem coverOver_agrees (x : CoverOver) (y : Outcome (Nat × Nat)) :
    coverOver x = y ↔ coverOverLaw x y := by
  simp [coverOver,coverOverLaw]; grind

def coverOverRule := rule coverOverLaw coverOver coverOver_agrees ⟨100,125000⟩

structure Transfer where
  ordinaryUnits : Nat
  lowerRateUnits : Nat
  deriving Repr, ToJson, FromJson

def transfer (x : Transfer) : Outcome (Nat × Nat) :=
  .ordinary (x.ordinaryUnits+x.lowerRateUnits,200*x.ordinaryUnits+5*x.lowerRateUnits)

def transferLaw (x : Transfer) (y : Outcome (Nat × Nat)) :=
  let units := x.ordinaryUnits + x.lowerRateUnits
  y = .ordinary (units,units*200 - x.lowerRateUnits*195)

theorem transfer_agrees (x : Transfer) (y : Outcome (Nat × Nat)) :
    transfer x = y ↔ transferLaw x y := by
  simp [transfer,transferLaw]; grind

def transferRule := rule transferLaw transfer transfer_agrees ⟨1,2⟩

structure Levy where
  taxableUnits : Nat
  deriving Repr, ToJson, FromJson

def levy (x : Levy) : Outcome (Nat × Nat) :=
  .ordinary (x.taxableUnits,200*x.taxableUnits)

def levyLaw (x : Levy) (y : Outcome (Nat × Nat)) :=
  ∃ n, n / 200 = x.taxableUnits ∧ n % 200 = 0 ∧ y = .ordinary (x.taxableUnits,n)

theorem levy_agrees (x : Levy) (y : Outcome (Nat × Nat)) :
    levy x = y ↔ levyLaw x y := by
  have h (v : Nat) : (v / 200 = x.taxableUnits ∧ v % 200 = 0) ↔ v = x.taxableUnits*200 := by omega
  simp only [levy,levyLaw,← and_assoc, h]
  simp [Nat.mul_comm,eq_comm]

def levyRule := rule levyLaw levy levy_agrees ⟨2⟩

structure Overlap where
  otherwiseDue4181Cents : Nat
  sameEvent5811TaxPaid : Bool
  deriving Repr, ToJson, FromJson

def overlap (x : Overlap) : Outcome (Nat × Nat) :=
  let exempt := if x.sameEvent5811TaxPaid then x.otherwiseDue4181Cents else 0
  .ordinary (exempt,x.otherwiseDue4181Cents-exempt)

def overlapLaw (x : Overlap) (y : Outcome (Nat × Nat)) :=
  if x.sameEvent5811TaxPaid then y = .ordinary (x.otherwiseDue4181Cents,0)
  else y = .ordinary (0,x.otherwiseDue4181Cents)

theorem overlap_agrees (x : Overlap) (y : Outcome (Nat × Nat)) :
    overlap x = y ↔ overlapLaw x y := by
  simp [overlap,overlapLaw]; grind

def overlapRule := rule overlapLaw overlap overlap_agrees ⟨9600,true⟩

theorem boundaries :
    voyage ⟨true,false,true,719,16,true,12⟩ = .ordinary (12,36) ∧
    voyage ⟨true,false,true,719,17,true,12⟩ = .ordinary (0,0) ∧
    voyage ⟨true,false,true,720,17,true,12⟩ = .ordinary (12,36) ∧
    voyage ⟨true,false,true,1440,17,false,12⟩ = .ordinary (0,0) ∧
    coverOver ⟨100,135000⟩ = .ordinary (105000,105000) := by decide +kernel

end TaxLaw.CheckFederalExciseBase
