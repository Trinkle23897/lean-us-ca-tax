import TaxLaw.DealerPremium
namespace TaxLaw.ReceiptsLaw
open Lean
open Listed
deriving instance Repr,ToJson,FromJson for Patronage,Fuel
deriving instance Repr,ToJson for Farmer
-- Changing TO income on receipt first binds the CCC method.
def loanChoice (x : Method × Nat) :=
 if permissible x.1 then some (commodity x.1 x.2) else none
theorem once_chosen (x : Method × Nat) (v : Nat) :
 loanChoice x = some v ↔
 (x.1.prior = some true → x.1.chosen ∨ x.1.consent) ∧
 (if x.1.chosen then v = x.2 else v = 0) := by
 simp [loanChoice,permissible,adheres,commodity];grind
-- Either patronage method binds. The date, if present, is the
-- taxpayer's valid regulatory notice of realization of a deferred
-- allocation. It establishes a minimum period overriding other bars.
def agricultural (x : Patronage) : Option Farmer :=
 if !x.eligibleNoncashAllocation || !adheres x.method ||
    !x.noticeOfGain.all California.Date.valid then none
 else some (farm x x.method.chosen)
def ReturnsDue (x : Patronage) (v : Farmer) : Prop :=
  x.eligibleNoncashAllocation ∧ (x.method.consent ∨
   x.method.prior.isNone ∨ x.method.prior = some x.method.chosen) ∧
  x.noticeOfGain.all California.Date.valid ∧
  v.included + v.disclosure = x.receivedFaceThisYear+x.redemptionOfDeferred ∧
  (if x.method.chosen then v.disclosure = 0 else v.included = x.redemptionOfDeferred) ∧
  v.assessmentCannotCloseBefore = x.noticeOfGain.map (fun d => ISO.afterMonths d 48) ∧
  (v.checkUnnotifiedGain = true ↔ x.redemptionOfDeferred > 0 ∧ x.noticeOfGain = none)
theorem notice_plus_four_years (x : Patronage) (v : Farmer) :
 agricultural x = some v ↔ ReturnsDue x v := by
 cases v; cases h : x.method.prior <;> cases d : x.noticeOfGain <;>
  simp [agricultural,adheres,h,d,ReturnsDue,farm] <;> grind

def threeCredits (x : Fuel) : Nat := x.determined40a+x.determined40Aa+x.determined40Ba
theorem fuel_determined (x : Fuel) (v : Nat) :
 some (threeCredits x) = some v ↔ v=x.determined40Ba+x.determined40Aa+x.determined40a := by
 simp [threeCredits];omega
-- Required inclusion in cost of service for ratemaking.
def nuclearAmount (x : Bool × Nat) := if x.1 then x.2 else 0
theorem decommissioning (x : Bool × Nat) (v : Nat) :
 some (nuclearAmount x) = some v ↔ (x.1 → v=x.2) ∧ (¬x.1 → v=0) := by
 simp [nuclearAmount];grind
def irrigation (caCorporation : Bool) (x : Water) :=
 if x.federalProjectAgriculturalDelivery &&
     (!caCorporation || (x.deliveredYear ≥ 1988 && x.beganYear ≥ 1989))
 then subsidy x else (0,0)
theorem no_related_deduction (caCorporation : Bool) (x : Water) (v : Nat × Nat) :
 some (irrigation caCorporation x) = some v ↔ v.2 = 0 ∧
 (if x.federalProjectAgriculturalDelivery ∧ x.paid < x.required ∧
    (caCorporation → 1988 ≤ x.deliveredYear ∧ 1989 ≤ x.beganYear)
   then v.1+x.paid=x.required else v.1=0) := by
 cases v;simp [irrigation,subsidy];grind
def repayCCC (yes : Bool) : Method × Nat := (⟨some true,false,yes⟩,36000)
def farmReturn (yes : Bool) : Patronage :=
 ⟨⟨some false,yes,false⟩,true,2200,990,some ⟨2025,4,30⟩⟩
def irrigationYear (y : Nat) : Water := ⟨true,y,1988,12500,12200⟩
end TaxLaw.ReceiptsLaw
