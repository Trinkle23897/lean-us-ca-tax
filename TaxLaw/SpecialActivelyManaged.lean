import TaxLaw.InstancesOfParticipation
namespace TaxLaw.BarrierLaw
open Lean
open Passive
/-- Federal line 6, for both Form 8582 and FTB 3801. The
    exclusions and deduction figures are the amounts actually
    affecting AGI, not an income ceiling or unused carryover. -/
structure PhaseAmount where
 adjustedGross : Int
 included86 : Nat
 excluded85c135and137 : Nat
 deducted219221and250 : Nat
 otherRestoredUnder8582 : Nat
 passiveLossActuallyUsed : Nat
 actualProfessionalRentalLoss : Nat
 deriving Repr,FromJson,ToJson
def beforePhase (x : PhaseAmount) :=
 modified x.adjustedGross x.included86
   (x.excluded85c135and137+x.deducted219221and250+x.otherRestoredUnder8582)
   x.passiveLossActuallyUsed x.actualProfessionalRentalLoss
theorem exclude_only_used (x : PhaseAmount) (v : Nat) :
 some (beforePhase x)=some v ↔
 (v:Int)=max 0 (x.adjustedGross+x.passiveLossActuallyUsed+x.actualProfessionalRentalLoss+
 x.excluded85c135and137+x.deducted219221and250+x.otherRestoredUnder8582-x.included86) := by
 simp only [beforePhase,modified,Option.some.injEq];omega
inductive Person
 | ordinary | separate (apartAllYear : Bool)
 | decedentsEstate (endLessThanTwoYears participatedBeforeDeath : Bool) (savedBySpouseBeforePhase : Nat)
 | other
 deriving Repr,FromJson,ToJson
def asClaimant : Person → Claimant
 | .ordinary=>.ordinary
 | .separate apart=>if apart then .apart else .livedTogetherMFS
 | .decedentsEstate within active saved=>estate within active saved
 | .other=>.notEligible
structure RentalLoss where
 claimant : Person
 magi : Nat
 netEligibleAllRelevantYears : Int
 netOtherActivities : Int
 deriving Repr,FromJson,ToJson
def allowedHere (x : RentalLoss) :=
 net (asClaimant x.claimant) x.magi x.netEligibleAllRelevantYears x.netOtherActivities
-- Closed formula in whole dollars with half-up rounding.
def allowanceNow (x : RentalLoss) :=
 match x.claimant with
 | .ordinary=>min 25000 ((150001-x.magi)/2)
 | .separate true=>min 12500 ((75001-x.magi)/2)
 | .decedentsEstate true true used=>
   (25000-used)-(x.magi-100000)/2
 | _=>0
theorem across_households (x : RentalLoss) :
 allowance (asClaimant x.claimant) x.magi false=allowanceNow x:=by
 unfold allowanceNow
 cases x.claimant with
 | ordinary | other=>simp [allowance,asClaimant,phaseStart,headLimit]<;>omega
 | separate b=>cases b <;>simp [allowance,asClaimant,phaseStart,headLimit]<;>omega
 | decedentsEstate p q s=>cases p <;>cases q <;>simp [asClaimant,estate,allowance,headLimit,phaseStart]<;>omega
theorem estate_and_apart (x : RentalLoss) (v : Netting) :
 some (allowedHere x)=some v ↔
 let total:=x.netEligibleAllRelevantYears+x.netOtherActivities
 v.eligibleRentalNet=x.netEligibleAllRelevantYears ∧ v.otherNet=x.netOtherActivities ∧
 v.special=min (allowanceNow x) (min (-total).toNat (-x.netEligibleAllRelevantYears).toNat) ∧
 v.special+v.passiveOnlySuspended=(-total).toNat ∧ v.netAllowed=total+v.passiveOnlySuspended:=by
 cases v;simp only [allowedHere,net,across_households,Option.some.injEq,Netting.mk.injEq];omega
end TaxLaw.BarrierLaw
