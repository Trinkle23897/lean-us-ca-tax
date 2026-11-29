import TaxLaw.MinimumRules
import TaxLaw.EquityUnderTwoSystems
import TaxLaw.ProtectedRules
namespace TaxLaw.MinimumLaw
open Lean
def ask (c : Code) (q : Question) : Given := ⟨c,some true,q⟩
def Gives (c : Code) (q : Question) (v : Reply) :=
   consequence (ask c q) = .effect v
theorem entered (c : Code) (q : Question) (v : Reply) :
    Gives c q v ↔ (findRule c q).result = some v := by
  change LiteralLaw.attach (program c) (some true) q = .effect v ↔ _
  rw [LiteralLaw.complete_effect]
  simp [program,library,ByText.Group.program,(findRule c q).correct v]
theorem liftRule {α : Type} (ctor : α → Reply) {v : α} {r : Option α}
   (ok : r = some v) : r.map ctor = some (ctor v) := by rw [ok];rfl

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2800000 in
theorem exclusion_names_match :
    names26 Code.creditLimit.words = excludedCitations.map Prod.fst := by decide +kernel

/-- Other paragraphs of §56 changed. This is the clause used for the
    two sets of option bases, even under the earlier Part VI reference. -/
theorem option_adjustment_unchanged :
    Code.taxAdjust.words[39]? = ProtectedLaw.Code.preTcja.words[73]? ∧
    Code.taxAdjust.words[39]? = Code.before56.words[69]? := by decide +kernel

inductive ExpressRule where
  | individualStatement | companyStatement | individualCapital
  deriving DecidableEq

def ExpressRule.law : ExpressRule → Code
  | .individualStatement => .noPersonBooks
  | .companyStatement => .noCompanyBooks
  | .individualCapital => .noCapitalCeiling

def ExpressRule.target : ExpressRule → WhereAndWhat
  | .individualStatement => (.personalCA,.afsi56A)
  | .companyStatement => (.corporateCA,.afsi56A)
  | .individualCapital => (.personalCA,.capitalCeiling55b3)

/-- Transcribe the entire sentence with the same reference that
    controls the operative rule. The Part of the RTC fixes the payer. -/
def negativeSentence : Subject → String
  | .afsi56A => "Section 56A of the Internal Revenue Code, relating to adjusted financial statement income, shall not apply."
  | .capitalCeiling55b3 => "Section 55(b)(3) of the Internal Revenue Code, relating to maximum rate of tax on net capital gain of noncorporate taxpayers, shall not apply."
  | _ => ""

theorem full_exclusion (r : ExpressRule) (governs : Option Bool) (p : WhereAndWhat) :
    r.law.words = [negativeSentence r.target.2] ∧
    consequence ⟨r.law,governs,.exclude p⟩ =
      match governs with
      | none => .review
      | some false => .outside
      | some true => .effect (.exclude (decide (r.target = p))) := by
  constructor
  · cases r <;> rfl
  cases governs with
  | none => rfl
  | some b =>
    cases b with
    | false => rfl
    | true => cases r <;> rfl

theorem removes_exact_reference (r : ExpressRule) (g : Option Bool) (p : WhereAndWhat) :
    consequence ⟨r.law,g,.exclude p⟩ = .effect (.exclude true) ↔
      g = some true ∧ p.1 = r.target.1 ∧ p.2 = r.target.2 := by
  rw [(full_exclusion r g p).2]
  cases g with
  | none => simp
  | some k =>
    cases k
    · simp
    simp only [SourceReading.Decision.effect.injEq, Reply.exclude.injEq,
      decide_eq_true_eq, true_and]
    rw [eq_comm,Prod.ext_iff]

theorem before_general_reference_date (r : ExpressRule) (changes : Option Bool) :
    whichText (r.target.1 == .corporateCA) ⟨r.target.2,false,changes⟩ = some .excludedHere :=
  by cases r <;> rfl

/-- The amount cannot change solely by shifting an item of income
    into or out of the capital column at a fixed total and exemption. -/
theorem all_capital_splits (p : ResidentBasis) (delta : Int) :
    Gives .noCapitalCeiling (.exclude (.personalCA,.capitalCeiling55b3)) (.exclude true) ∧
    Gives .noCapitalCeiling
      (.resident {p with amtiBeforeCapitalIncome := p.amtiBeforeCapitalIncome - delta,
                         taxableCapitalIncome := p.taxableCapitalIncome + delta}) (.resident (residentTMT p)) :=
  ⟨rfl,(entered ..).mpr (liftRule .resident (congrArg some (same_total_with_gains p delta)))⟩

set_option maxHeartbeats 800000 in
theorem same_date_after_renumbering (w : Well) (d : California.Date) (v : Bool) :
    Code.stateDrill.words[1]?.map (fun t => t.toList.drop 4) =
      Code.earlierDrill.words[2]?.map (fun t => t.toList.drop 4) ∧
    (Gives .earlierDrill (.dateIDC (w,d)) (.dateIDC v) ↔
     Gives .stateDrill (.dateIDC (w,d)) (.dateIDC v)) := by
  constructor
  · decide +kernel
  · rw [entered,entered]
    change (excludedIDC (w,d)).map Reply.dateIDC = some (.dateIDC v) ↔
           (excludedIDC (w,d)).map Reply.dateIDC = some (.dateIDC v)
    exact Iff.rfl
end TaxLaw.MinimumLaw
