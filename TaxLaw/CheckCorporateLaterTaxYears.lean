import TaxLaw.CheckCorporatePredecessor

namespace TaxLaw.CheckCorporate.LaterYears
open Lean StatutoryCheck
open California (Date)

inductive Window where
  | settlement | transmission | historicRenewal | gamesStage

def Allows (w : Window) (start : Date) : Prop :=
  match w with
  | .settlement => 20260101 ≤ start.stamp ∧ start.stamp < 20300101
  | .transmission => 20260101 ≤ start.stamp ∧ start.stamp < 20360101
  | .historicRenewal => 20270101 ≤ start.stamp ∧ start.stamp < 20320101
  | .gamesStage => 20260101 ≤ start.stamp

def gap := "提供 2025 税年起日，免将 2026 年申报日当作税年起日"

theorem tax_year_begins (w : Window) (start : Date) (h : salesYear start) :
    ¬Allows w start := by
  simp [salesYear] at h
  cases w <;> unfold Allows <;> omega

def earlierTaxYear (start : Date) : Outcome Unit := requireFacts (salesYear start) gap .outside

def Commencement (w : Window) (start : Date) (y : Outcome Unit) :=
  Supported (salesYear start) gap (¬Allows w start ∧ y = .outside) y

theorem fiscal_start (w : Window) (start : Date) (y : Outcome Unit) :
    earlierTaxYear start = y ↔ Commencement w start y := by
  have := tax_year_begins w start
  unfold earlierTaxYear Commencement requireFacts Supported
  grind

def calendar (w : Window) := rule (Commencement w) earlierTaxYear (fiscal_start w) ⟨2025,12,1⟩

/-- Section 6829.5 adds a substantive personal liability. Do not infer it from
an audit date. A 2025 purchase may be followed by use after the enactment. -/
structure ShellEvents where
  purchase : Date
  firstStateStorageOrUse : Date
  sellerDepartmentOrDMVTaxPaymentDefault : Date
  deriving Repr, ToJson, FromJson

def dates (x : ShellEvents) :=
  x.purchase.valid && x.firstStateStorageOrUse.valid && x.sellerDepartmentOrDMVTaxPaymentDefault.valid &&
    x.purchase.stamp ≤ x.firstStateStorageOrUse.stamp &&
    (salesYear x.purchase || salesYear x.firstStateStorageOrUse || salesYear x.sellerDepartmentOrDMVTaxPaymentDefault)

def notLiableThen (x : ShellEvents) :=
  (x.firstStateStorageOrUse.stamp < 20260930 && x.sellerDepartmentOrDMVTaxPaymentDefault.stamp < 20260930) ||
    !Procedure.withinMonths x.purchase 12 x.firstStateStorageOrUse

def happened := "核实购买、首次州内使用或储存及未缴税的日期"
def later := "须核跨 2026-09-30 新法施行日的事实与 §6829.5 对既有购入是否适用"

def eventRule (x : ShellEvents) : Outcome Unit :=
  requireFacts (dates x) happened (requireFacts (notLiableThen x) later .outside)

def EarlierLiability (x : ShellEvents) (y : Outcome Unit) :=
  Supported (dates x) happened
    (Supported ((x.firstStateStorageOrUse.stamp < 20260930 ∧
        x.sellerDepartmentOrDMVTaxPaymentDefault.stamp < 20260930) ∨
      ¬(x.purchase.stamp ≤ x.firstStateStorageOrUse.stamp ∧
        x.firstStateStorageOrUse.stamp ≤ (Procedure.months x.purchase 12).stamp))
     later (y = .outside) y) y

theorem personal_liability_date (x : ShellEvents) (y : Outcome Unit) :
    eventRule x = y ↔ EarlierLiability x y := by
  apply supported Iff.rfl
  apply supported _ eq_comm
  simp [notLiableThen,Procedure.withinMonths]
  grind

def shell := rule EarlierLiability eventRule personal_liability_date
  ⟨⟨2025,10,20⟩,⟨2025,10,29⟩,⟨2025,12,1⟩⟩

theorem purchase_then_later_entry :
    eventRule ⟨⟨2025,10,1⟩,⟨2026,10,1⟩,⟨2026,11,1⟩⟩ = .needs later ∧
    eventRule ⟨⟨2025,10,1⟩,⟨2026,10,2⟩,⟨2026,11,1⟩⟩ = .outside := by decide +kernel
end TaxLaw.CheckCorporate.LaterYears
