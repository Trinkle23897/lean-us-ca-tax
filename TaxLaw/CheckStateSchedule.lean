import TaxLaw.StatutoryCheck
import California.Income
import California.FTB

namespace TaxLaw.CheckStateSchedule
open StatutoryCheck California Lean
open TaxCode.Individual (Filing)

inductive ReturnKind where
  | person (filing : Filing) (lumpSum17504b accountingChangeShortYear : Bool)
  | estate | trust | commonTrustFund
  deriving Repr, DecidableEq, FromJson, ToJson

def status : ReturnKind → Filing
  | .person f _ _ => f
  | _ => .single

def useTable (r : ReturnKind) (ti : Nat) : Bool :=
  match r with
  | .person _ lump short => !(lump || short) && ti ≤ 100000
  | _ => false

def Eligible (r : ReturnKind) (ti : Nat) : Prop :=
  r = .person (status r) false false ∧ ti ≤ 100000

theorem table_domain (r : ReturnKind) (ti : Nat) : useTable r ti ↔ Eligible r ti := by
  cases r <;> simp [status, Eligible, useTable] <;> grind

/-- The table at zero is implicit. Each positive amount up to the
    ceiling has an entry in the certified FTB tables. -/
def due (r : ReturnKind) (ti : Nat) : Int :=
  if useTable r ti then regularTax (status r) ti else schedule (bands (status r)) ti

def OnReturn (r : ReturnKind) (ti : Nat) (v : Int) : Prop :=
  (Eligible r ti ∧
    ((ti = 0 ∧ v = 0) ∨ (0 < ti ∧ listedTax (status r) ti published.rows = some v))) ∨
  (¬Eligible r ti ∧ v = schedule (bands (status r)) ti)

theorem listed_or_scheduled (r : ReturnKind) (ti : Nat) (v : Int) :
    due r ti = v ↔ OnReturn r ti v := by
  by_cases h : Eligible r ti
  · have e := (table_domain r ti).2 h
    by_cases z : ti = 0
    · subst ti
      have atZero (f : Filing) : regularTax f 0 = 0 := by cases f <;> decide +kernel
      simp [due, e, OnReturn, h, atZero, eq_comm]
    · have hi := h.2
      have pos : 0 < ti := by omega
      have t := ftb_table_every_dollar (status r) ti (by omega) (by omega)
      simp [due, e, OnReturn, h, z, pos, t]
  · have e := mt (table_domain r ti).1 h
    simp [due, e, OnReturn, h, eq_comm]

structure Base where
  kind : ReturnKind
  taxable : Nat
  deriving Repr, FromJson, ToJson

inductive Method where
  | table (section17041Tax : Int)
  | rateSchedule (section17041Tax : Int)
  deriving Repr, DecidableEq, ToJson

def compute (x : Base) : Outcome Method :=
  let v := due x.kind x.taxable
  if useTable x.kind x.taxable then .ordinary (.table v) else .special (.rateSchedule v)

def ReturnTax (x : Base) (v : Outcome Method) : Prop :=
  ∃ t, OnReturn x.kind x.taxable t ∧
    ((Eligible x.kind x.taxable ∧ v = .ordinary (.table t)) ∨
     (¬Eligible x.kind x.taxable ∧ v = .special (.rateSchedule t)))

theorem selected (x : Base) (v : Outcome Method) : compute x = v ↔ ReturnTax x v := by
  simp only [ReturnTax, ← listed_or_scheduled, ← table_domain, compute]
  grind

def tables := rule ReturnTax compute selected ⟨.person .single false true, 12349⟩

/-- The joint schedule reflects twice the single brackets. Apply the
    published Y column and bases, which include FTB rounding. -/
theorem doubled :
    (bands .mfj).map (·.lower) = (bands .single).map (fun b => 2*b.lower) ∧
    (bands .mfj).map (·.rate) = (bands .single).map (·.rate) ∧
    (bands .qss) = (bands .mfj) := by decide +kernel

def splitStatus (r : ReturnKind) := status r == Filing.mfj || status r == Filing.qss

def joint (x : Base) : Outcome Method :=
  if splitStatus x.kind then compute x else .outside

def JointStatus (x : Base) : Prop :=
  ∃ a b, x.kind = .person .mfj a b ∨ x.kind = .person .qss a b

def Under17045 (x : Base) (y : Outcome Method) : Prop :=
  (JointStatus x ∧ ReturnTax x y) ∨ (¬JointStatus x ∧ y = .outside)

theorem joint_agrees (x : Base) (y : Outcome Method) : joint x = y ↔ Under17045 x y := by
  have both : splitStatus x.kind ↔ JointStatus x := by
    simp only [JointStatus, splitStatus]
    cases x.kind <;> simp [status] <;> grind
  simp only [joint, Under17045, ← both, ← selected]
  grind

def doubledReturn := rule Under17045 joint joint_agrees ⟨.person .qss false false, 125000⟩

def priorX : List Int := [721314,432787,360659,70606,55866,40245,25499,10756,0]
def priorZ : List Int := [980987,588593,490493,96107,81364,65744,51000,21527,0]
def indexed2025 (b : Int) := (103*b + 50) / 100

theorem brackets_from_2024 :
    priorX.map indexed2025 = (bands .single).map (·.lower) ∧
    priorZ.map indexed2025 = (bands .hoh).map (·.lower) := by decide +kernel

theorem exclusions_change_tax :
    due (.person .single false false) 12349 = 135 ∧
    due (.person .single false true) 12349 = 136 ∧
    due .estate 12349 = 136 ∧
    joint ⟨.person .qss false false, 125000⟩ = .special (.rateSchedule 4768) := by
  decide +kernel

structure Local where
  localEntity : Bool
  onPersonalIncome : Bool
  businessLicense : Bool
  measuredByGrossReceipts : Bool
  otherwiseAuthorized : Bool
  deriving Repr, FromJson, ToJson

inductive LocalTax where
  | prohibited | noBarUnder17041point5
  deriving Repr, DecidableEq, ToJson

def levy (x : Local) : Outcome LocalTax :=
  if !x.localEntity then .outside
  else if x.businessLicense && x.measuredByGrossReceipts && x.otherwiseAuthorized then
    .special .noBarUnder17041point5
  else if x.onPersonalIncome then .ordinary .prohibited
  else .outside

def Ban (x : Local) (v : Outcome LocalTax) : Prop :=
  let preserved := x.businessLicense ∧ x.measuredByGrossReceipts ∧ x.otherwiseAuthorized
  (x.localEntity ∧ preserved ∧ v = .special .noBarUnder17041point5) ∨
  (x.localEntity ∧ ¬preserved ∧ x.onPersonalIncome ∧ v = .ordinary .prohibited) ∨
  ((¬x.localEntity ∨ (¬preserved ∧ ¬x.onPersonalIncome)) ∧ v = .outside)

theorem local_levy (x : Local) (y : Outcome LocalTax) : levy x = y ↔ Ban x y := by
  unfold Ban levy
  grind

def localLicense := rule Ban levy local_levy ⟨true,true,true,true,true⟩

end TaxLaw.CheckStateSchedule
