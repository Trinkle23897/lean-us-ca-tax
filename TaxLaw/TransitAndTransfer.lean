import TaxLaw.FarmReceipts
import TaxLaw.EmployeeBenefits
namespace TaxLaw.ReceiptsLaw
open Lean
open Listed Fringe
deriving instance Repr,ToJson,FromJson for Moving,Donation
def relocation82 (x : Moving) : Option Nat :=
 if x.excluded132a6>x.paidOrAccrued then none else
 some (if x.employmentOrSelfEmploymentResidenceMove then x.paidOrAccrued-x.excluded132a6 else 0)
theorem compensation_for_move (x : Moving) (v : Nat) :
 relocation82 x = some v ↔ x.excluded132a6 ≤ x.paidOrAccrued ∧
   (if x.employmentOrSelfEmploymentResidenceMove then v+x.excluded132a6=x.paidOrAccrued else v=0) := by
 simp [relocation82];grind
-- One transfer. Recognition already determined under other provisions.
inductive GiftResult where
 | noSaleUnder84
 | deemedTransfer (date : California.Date) (realized newBasis : Nat)
 deriving DecidableEq,Repr,ToJson
def transfer84 (x : Donation) : Option GiftResult :=
 if !x.transferDay.valid then none
 else if !deemedSale x then some .noSaleUnder84
 else if x.recognized > x.value-x.basis then none
 else some (.deemedTransfer x.transferDay x.value (x.basis+x.recognized))
theorem both_sides (x : Donation) (v : GiftResult) :
 transfer84 x = some v ↔ x.transferDay.valid ∧
 match v with
 | .noSaleUnder84 => ¬x.to527e1 ∨ x.value ≤ x.basis
 | .deemedTransfer day amount basis => x.to527e1 ∧ x.value>x.basis ∧ day=x.transferDay ∧
       amount=x.value ∧ basis=x.basis+x.recognized ∧ basis≤amount := by
 cases v <;> simp [transfer84,deemedSale] <;> grind
def politicalDay (fair : Nat) : Donation := ⟨true,⟨2025,10,22⟩,fair,12000,fair-12000⟩

-- Ride facts encode regular daily commute, actual pass and eligible
-- dependent, incidental ridesharing, statutory subscription taxi,
-- qualifying highway bus acquisition and placed-in-service election.
def ListedRide : Ride → Prop
 | .dailyPool p seats => p ≤ seats ∧
   ((seats<7 ∧ p≥2) ∨ (seats≥7 ∧ seats<16 ∧ p≥7) ∨ (seats≥16 ∧ p≥16))
 | .publicTransit s dependentStudent => s≥16 ∧ ¬dependentStudent
 | .privateBus s m n e => e ∧ s≥7 ∧ n>0 ∧ m≤n ∧ n≤2*m
 | .other => False
 | _ => True
theorem commuting_modes (r : Ride) : Fringe.form r ↔ ListedRide r := by
 cases r <;> simp [Fringe.form,ListedRide] <;> grind
-- §17149(b) is an inclusive list. Keep other ridesharing covered by
-- (a) and (c)(5) distinct from the defined categories.
structure Commuter where
  benefit : Transport
  otherIncidentalInCARideshare : Bool
  deriving Repr,ToJson,FromJson
def otherMode : Ride → Bool
 | .other => true
 | _ => false
def exemptRide (x : Commuter) :=
 if ride x.benefit || (otherMode x.benefit.arrangement && x.otherIncidentalInCARideshare &&
                        x.benefit.employerForEmployeeInCAExcludingSalary) then x.benefit.value else 0
def Service (x : Commuter) : Prop :=
 x.benefit.employerForEmployeeInCAExcludingSalary ∧
   (ListedRide x.benefit.arrangement ∨ (x.benefit.arrangement = .other ∧ x.otherIncidentalInCARideshare))
theorem excludes_nonwage (x : Commuter) (v : Nat) :
 some (exemptRide x) = some v ↔
 (Service x → v=x.benefit.value) ∧ (¬Service x → v=0) := by
 have p (r : Ride) : otherMode r ↔ r = .other := by cases r <;> simp [otherMode]
 have q := commuting_modes x.benefit.arrangement
 have y := p x.benefit.arrangement
 simp [exemptRide,ride,Service];grind
-- The benefit here is the portion of the employer cash allowance
-- actually spent for ridesharing. No exclusion of other cash.
def cashOut (x : Nat × Commuter) : Option Nat :=
 if x.2.benefit.value>x.1 then none else some (x.1-exemptRide x.2)
theorem spend_and_exclude (x : Nat × Commuter) (v : Nat) :
 cashOut x = some v ↔ x.2.benefit.value ≤ x.1 ∧
 (Service x.2 → v+x.2.benefit.value=x.1) ∧ (¬Service x.2 → v=x.1) := by
 have p := (excludes_nonwage x.2 _).mp rfl
 by_cases h : Service x.2
 · simp [cashOut,h,p.1 h]; omega
 · simp [cashOut,h,p.2 h]; omega
def commuteSeats (n : Nat) : Nat × Commuter := (750,⟨⟨true,.publicTransit n false,200⟩,false⟩)
end TaxLaw.ReceiptsLaw
