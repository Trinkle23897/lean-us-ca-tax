import TaxLaw.SourceReading
import TaxLaw.Households

namespace TaxLaw.Listed
open SourceReading Lean

inductive Award
  | prize
  | excluded117 | deMinimis132
  | listedAchievement (unsolicited noServices directedTransfer170c1Or2 : Bool)
  | employee274j (cost deductibleIfTaxable : Nat)
  | olympicOrParalympic (agiWithoutD : Int) (separate : Bool)
  deriving Repr, ToJson, FromJson

def award (v : Nat) : Award → Nat
  | .prize => v
  | .excluded117 | .deMinimis132 => 0
  | .listedAchievement a b c => if a && b && c then 0 else v
  | .employee274j cost deductible =>
    if cost ≤ deductible then 0 else max (min v (cost-deductible)) (v-deductible)
  | .olympicOrParalympic agi separate => if agi ≤ (if separate then 500000 else 1000000) then 0 else v

def prize : Article "US:74" := ⟨direct (fun _ : Nat × Award => true) (fun x => award x.1 x.2)⟩

theorem no_overvaluation (v c d : Nat) : award v (.employee274j c d) ≤ v := by
  simp only [award]; split <;> omega

theorem award_conditions (v : Nat) (pos : 0 < v) (a b c : Bool) :
    award v (.listedAchievement a b c) = 0 ↔ a = true ∧ b = true ∧ c = true := by
  simp [award, Nat.ne_of_gt pos, and_assoc]

structure Moving where
  employmentOrSelfEmploymentResidenceMove : Bool
  paidOrAccrued : Nat
  excluded132a6 : Nat

def moving : Article "US:82" :=
  ⟨direct Moving.employmentOrSelfEmploymentResidenceMove (fun x => x.paidOrAccrued-x.excluded132a6)⟩

def parking : Article "CA:17090" :=
  ⟨direct (fun _ : Nat × Nat => true) (fun x => x.1 - x.2)⟩

structure Donation where
  to527e1 : Bool
  transferDay : Date
  value : Nat
  basis : Nat
  recognized : Nat

def deemedSale (x : Donation) := x.to527e1 && x.basis < x.value
def political : Article "US:84" :=
  ⟨direct deemedSale (fun x => (x.transferDay,x.value,x.basis+x.recognized))⟩

theorem no_deemed_loss (x : Donation) (h : x.value ≤ x.basis) :
    deemedSale x = false := by simp [deemedSale,Nat.not_lt.mpr h]

structure Bond where
  governmentExcludableDealerInventory : Bool
  otherThanCostInventory : Bool
  disposed : Bool
  heldAtYearEnd : Bool
  disposedWithin30Days : Bool
  maturityAndFirstCallBeyond5 : Bool
  profitExclusiveOfInterest : Bool
  disallowance171a2 : Nat
  basisAdjustment1016a5 : Nat

def excepted (x : Bond) : Bool := x.disposed && x.profitExclusiveOfInterest &&
  (x.disposedWithin30Days || x.maturityAndFirstCallBeyond5)

/-- Positive reductions (cost of securities sold, adjusted basis). -/
def premium (x : Bond) : Nat × Nat :=
  if x.otherThanCostInventory then
    if x.maturityAndFirstCallBeyond5 then
      (if x.heldAtYearEnd || !x.disposed then 0 else x.basisAdjustment1016a5,0)
    else (x.disallowance171a2,0)
  else (0,if x.disposed then x.basisAdjustment1016a5 else 0)

def reduction (x : Bond) := if excepted x then (0,0) else premium x
def dealer : Article "US:75" :=
  ⟨checked Bond.governmentExcludableDealerInventory excepted premium (fun _ => (0,0)) reduction
    (fun _ _ => rfl)⟩

theorem no_double_premium (x : Bond) :
    (reduction x).1 = 0 ∨ (reduction x).2 = 0 := by
  unfold reduction premium
  split
  · exact .inl rfl
  · split
    · split <;> exact .inr rfl
    · exact .inl rfl

structure Method where
  prior : Option Bool
  chosen : Bool
  consent : Bool
  deriving Repr, ToJson, FromJson

def adheres (m : Method) := m.consent || m.prior.all (· == m.chosen)

-- The no-election method under §77 does not bind. Both choices
-- under the state patronage provisions do.
def permissible (m : Method) := m.prior != some true || adheres m
def commodity (m : Method) (received : Nat) := if m.chosen then received else 0

def loanRule := checked (fun x : Method × Nat => permissible x.1)
  (fun x => x.1.chosen) (fun _ => 0) (fun x => x.2)
  (fun x => commodity x.1 x.2) (fun _ _ => rfl)
def ccc : Article "US:77" := ⟨loanRule⟩
def cccState : Article "CA:24273" := ⟨loanRule⟩

structure Patronage where
  method : Method
  eligibleNoncashAllocation : Bool
  receivedFaceThisYear : Nat
  redemptionOfDeferred : Nat
  noticeOfGain : Option Date

structure Farmer where
  included : Nat
  disclosure : Nat
  assessmentCannotCloseBefore : Option Date
  checkUnnotifiedGain : Bool
  deriving DecidableEq

def farm (x : Patronage) (accrue : Bool) : Farmer :=
  ⟨(if accrue then x.receivedFaceThisYear else 0) + x.redemptionOfDeferred,
   if accrue then 0 else x.receivedFaceThisYear,
   x.noticeOfGain.map (fun d => ISO.afterMonths d 48),
   x.redemptionOfDeferred > 0 && x.noticeOfGain.isNone⟩

def farmerRule := checked (fun x => x.eligibleNoncashAllocation && adheres x.method)
  (fun x => !x.method.chosen) (fun x => farm x true) (fun x => farm x false)
  (fun x => farm x x.method.chosen) (by intro x _; cases x.method.chosen <;> rfl)
def farmIndividual : Article "CA:17086" := ⟨farmerRule⟩
def farmCorporation : Article "CA:24273.5" := ⟨farmerRule⟩

theorem revocation_requires_consent (m : Method) (p : m.prior = some true) (n : m.chosen = false) :
    permissible m = m.consent ∧ adheres m = m.consent := by simp [permissible,adheres,p,n]

theorem report_now_realize_later (x : Patronage) :
    (farm x false).included = x.redemptionOfDeferred ∧
    (farm x false).disclosure = x.receivedFaceThisYear ∧
    (farm x true).included = x.receivedFaceThisYear + x.redemptionOfDeferred := by simp [farm]

structure Fuel where
  determined40a : Nat
  determined40Aa : Nat
  determined40Ba : Nat

def fuel : Article "US:87" :=
  ⟨direct (fun _ : Fuel => true) (fun x => x.determined40a+x.determined40Aa+x.determined40Ba)⟩

def decommissionRule := direct (fun x : Bool × Nat => x.1) Prod.snd
def nuclear : Article "US:88" := ⟨decommissionRule⟩
def nuclearCA : Article "CA:24275" := ⟨decommissionRule⟩

structure Water where
  federalProjectAgriculturalDelivery : Bool
  beganYear : Nat
  deliveredYear : Nat
  required : Nat
  paid : Nat
  deriving Repr, ToJson, FromJson

def subsidy (x : Water) : Nat × Nat := (x.required-x.paid,0)
def water : Article "US:90" := ⟨direct Water.federalProjectAgriculturalDelivery subsidy⟩
def stateWater : Article "CA:24276" :=
  ⟨direct (fun x => x.federalProjectAgriculturalDelivery && x.deliveredYear ≥ 1988 && x.beganYear ≥ 1989)
    subsidy⟩

theorem no_offset (x : Water) :
    (subsidy x).1 + min x.required x.paid = x.required ∧ (subsidy x).2 = 0 := by
  simp [subsidy]

end TaxLaw.Listed
