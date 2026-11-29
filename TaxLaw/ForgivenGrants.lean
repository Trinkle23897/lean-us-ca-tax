import TaxLaw.GrantPeriod
namespace TaxLaw.ExclusionLaw
open Lean
open Aid
-- Receipts are from an admissible comparison under 15 USC 636
-- (a)(37), including SBA aggregation. No automatic preservation
-- does not itself deny a deduction under independent authority.
def Qualifies (x : Grant) : Prop :=
  ¬x.publiclyTraded ∧ ∃ c ∈ x.validComparisons, c.earlier > 0 ∧
       4*(c.earlier-c.later) ≥ c.earlier
theorem quarter_reduction (x : Grant) : benefit x ↔ Qualifies x := by
 have p (c : Receipts) : down c ↔ c.earlier>0 ∧ 4*(c.earlier-c.later)≥c.earlier := by
   simp [down];omega
 simp [benefit,Qualifies,p]
theorem protection_iff (x : Grant) :
 additional x = .preserveOrdinaryDeductionsBasisAttributes ↔
 x.program ∈ [Program.eidlGrant,.targetedEIDL,.restaurant9009c] ∨
    (x.program ∈ [Program.pppCover7A,.pppSecondDraw,.venue9009a] ∧ Qualifies x) := by
 rw [←quarter_reduction]
 cases h : x.program <;> simp [additional,mustQualify,h]
theorem nonqualification_still_excluded (x : Grant)
    (eligibleGrant : mustQualify x.program) (ineligibleTaxpayer : ¬Qualifies x) :
 (treatment x).excluded=some x.amount ∧ (treatment x).supplementary=.noAutomaticPreservation := by
 have e : ¬benefit x := fun h => ineligibleTaxpayer ((quarter_reduction _).mp h)
 have t : x.program ≠ .ray103c10 := by simp [mustQualify] at eligibleGrant;grind
 simp [treatment,t,additional,eligibleGrant,e]

def specialTreatment (x : Grant) (output : OtherRule) : Prop :=
 match output with
 | .injuries104a2 => x.program=.ray103c10
 | .notEarned17052And170521 => x.program ∈ [Program.HOPEdepositAndReturns,.HOPEwithdrawByEligibleYouth]
 | .passThrough6417c1CD => x.program=.elective6417
 | .passThrough6418c1AB n => x.program=.transfer6418 ∧ n=x.considerationPaid6418
 | .auditPermittedProcedureExempt => x.program ∈ [Program.osbaExec182,.osba1210083,.osbaVenues,.osbaSickLeave]
 | .preserveOrdinaryDeductionsBasisAttributes =>
    (x.program ∈ [Program.eidlGrant,.targetedEIDL,.restaurant9009c]) ∨
       (mustQualify x.program ∧ Qualifies x)
 | .noAutomaticPreservation => mustQualify x.program ∧ ¬Qualifies x
 | .none => ¬mustQualify x.program ∧ x.program ∉
       [Program.eidlGrant,.targetedEIDL,.restaurant9009c,.HOPEdepositAndReturns,.HOPEwithdrawByEligibleYouth,
        .elective6417,.transfer6418,.ray103c10,.osbaExec182,.osba1210083,.osbaVenues,.osbaSickLeave]
theorem program_specific (x : Grant) : specialTreatment x (additional x) := by
 cases h : x.program <;> simp [additional,mustQualify,h,specialTreatment]
 all_goals cases a : benefit x <;> simp [←quarter_reduction,a]
def forgiveness (p : Program) (turnover : Nat) : ProgramReceipt :=
 let s := publicGrant p 2021
 {s with payment:={s.payment with amount:=15000, validComparisons:=[⟨120000,turnover⟩]}}

-- A separate status test on a specified day. A later repeal
-- alone cannot decide a later return for an earlier fiscal year.
inductive Status where
 | beforeSunset | inoperative | repealed
 deriving DecidableEq,Repr,ToJson
def enactment (suspend repeal : Nat) (x : California.Date) : Option Status :=
 if !x.valid || suspend>repeal then none
 else if x.stamp<suspend then some .beforeSunset else
     if x.stamp<repeal then some .inoperative else some .repealed
theorem suspension_vs_repeal (suspend repeal : Nat) (x : California.Date) (v : Status) :
 enactment suspend repeal x = some v ↔
 suspend≤repeal ∧ x.valid ∧ (v = .beforeSunset ↔ x.stamp<suspend) ∧
  (v = .repealed ↔ x.stamp≥repeal) := by
 cases v <;> simp [enactment] <;> grind
end TaxLaw.ExclusionLaw
