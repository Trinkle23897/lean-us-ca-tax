import TaxLaw.StatutoryCheck
import California.Nominal

namespace TaxLaw.CheckPublicAppropriations
open Lean StatutoryCheck
open California (Date)

inductive Officer where
  | secretaryOfTreasury | attorneyGeneral
  deriving Repr, ToJson, DecidableEq

structure Charge where
  chapter : Nat
  relatesToAdministrationOfChapter53 : Bool
  differentExpressRule : Bool
  deriving Repr, ToJson, FromJson

def governs (q : Charge) : Outcome Officer :=
  if q.differentExpressRule then .outside else
  if q.chapter == 53 || (61 ≤ q.chapter && q.chapter ≤ 80 && q.relatesToAdministrationOfChapter53) then
    .special .attorneyGeneral else .ordinary .secretaryOfTreasury

def Division (q : Charge) (v : Outcome Officer) :=
  let special := q.chapter = 53 ∨ (q.relatesToAdministrationOfChapter53 ∧ 60 < q.chapter ∧ q.chapter < 81)
  (q.differentExpressRule ∧ v = .outside) ∨
  (¬q.differentExpressRule ∧ ((special ∧ v = .special .attorneyGeneral) ∨
    (¬special ∧ v = .ordinary .secretaryOfTreasury)))

theorem particular_authority (q : Charge) (v : Outcome Officer) :
    governs q = v ↔ Division q v := by simp [governs,Division]; grind

def title26 := rule Division governs particular_authority ⟨65,false,false⟩

/-- P.L. 119-75, 140 Stat. 444-445, a separate appropriation note. -/
def itReportDate (quarterEnd : Date) := California.Statute.plusDays 30 quarterEnd
theorem first_full_quarter : itReportDate ⟨2026,6,30⟩ = ⟨2026,7,30⟩ := by decide +kernel

inductive Fund where
  | highway | boating | tank
  deriving Repr, ToJson, DecidableEq

inductive Bar where
  | noTriggerForThisExpense
  | grandfatheredLiquidation
  | noFurtherAppropriation (fromDay : Date)
  | noFurtherAppropriationOrPayment (fromDay : Date)
  deriving Repr, ToJson, DecidableEq

structure Expense where
  paid : Date
  otherwisePermittedByFundStatute : Bool
  liquidatesLawfulCommitmentOf : Option Date
  deriving Repr, ToJson, FromJson

structure Status where
  under2025Text : Bar
  underExtension : Bar
  deriving Repr, ToJson, DecidableEq

def ban (t : Fund) (d : Date) := if t == .boating then Bar.noFurtherAppropriationOrPayment d
  else .noFurtherAppropriation d

def valid (x : Expense) := x.paid.valid &&
  x.liquidatesLawfulCommitmentOf.all (fun d => d.valid && d.stamp ≤ x.paid.stamp)

def screen (t : Fund) (cut : Nat) (x : Expense) :=
  if x.otherwisePermittedByFundStatute then .noTriggerForThisExpense
  else if x.liquidatesLawfulCommitmentOf.any (fun d => d.stamp < cut) then .grandfatheredLiquidation
  else ban t x.paid

def both (t : Fund) (x : Expense) : Outcome Status :=
  if !valid x then .needs "Verify the obligation and expense dates."
  else .ordinary ⟨screen t 20261001 x,screen t 20261212 x⟩

def Legal (t : Fund) (cut : Nat) (x : Expense) (r : Bar) :=
  let safe := ∃ d, x.liquidatesLawfulCommitmentOf = some d ∧ cut > d.stamp
  (x.otherwisePermittedByFundStatute ∧ r = .noTriggerForThisExpense) ∨
  (¬x.otherwisePermittedByFundStatute ∧ ((safe ∧ r = .grandfatheredLiquidation) ∨
     (¬safe ∧ ((t = .boating ∧ r = .noFurtherAppropriationOrPayment x.paid) ∨
                (t ≠ .boating ∧ r = .noFurtherAppropriation x.paid)))))

theorem cutoff (t : Fund) (cut : Nat) (x : Expense) (r : Bar) : screen t cut x = r ↔ Legal t cut x r := by
  cases n : x.liquidatesLawfulCommitmentOf <;> simp [screen,Legal,ban,n] <;> grind

def Versions (t : Fund) (x : Expense) (v : Outcome Status) :=
  (¬valid x ∧ v = .needs "Verify the obligation and expense dates.") ∨
  (valid x ∧ ∃ a b, Legal t 20261001 x a ∧ Legal t 20261212 x b ∧ v = .ordinary ⟨a,b⟩)

theorem expenditure (t : Fund) (x : Expense) (v : Outcome Status) :
    both t x = v ↔ Versions t x v := by
  simp only [Versions,←cutoff,both]
  cases valid x <;> simp <;> exact eq_comm

def grandfather (t : Fund) := rule (Versions t) (both t) (expenditure t)
  ⟨⟨2025,12,1⟩,false,some ⟨2025,6,30⟩⟩

theorem december_eleven :
    both .tank ⟨⟨2026,12,14⟩,false,some ⟨2026,12,11⟩⟩ =
      .ordinary ⟨.noFurtherAppropriation ⟨2026,12,14⟩,.grandfatheredLiquidation⟩ ∧
    both .tank ⟨⟨2026,12,14⟩,false,some ⟨2026,12,12⟩⟩ =
      .ordinary ⟨.noFurtherAppropriation ⟨2026,12,14⟩,.noFurtherAppropriation ⟨2026,12,14⟩⟩ :=
    by decide +kernel

inductive Office where
  | workersCompensation | management | inspectorGeneral | treasury
  deriving Repr, ToJson, FromJson, DecidableEq

structure BlackLung where
  fiscalYearEnding : Nat
  office : Office
  authorizedAdministrativePurpose : Bool
  alreadyUsed : Nat
  proposed : Nat
  deriving Repr, ToJson, FromJson

def ceiling : Office → Nat
  | .workersCompensation => 50684000
  | .management => 39086000
  | .inspectorGeneral => 373000
  | .treasury => 356000

def remaining (x : BlackLung) : Outcome Nat :=
  if x.fiscalYearEnding != 2026 || !x.authorizedAdministrativePurpose then .outside
  else .ordinary (min x.proposed (ceiling x.office - x.alreadyUsed))

def Budget (x : BlackLung) (v : Outcome Nat) :=
  let covers := x.fiscalYearEnding = 2026 ∧ x.authorizedAdministrativePurpose
  let maximum := ceiling x.office
  (¬covers ∧ v = .outside) ∨ (covers ∧ ∃ n, n ≤ x.proposed ∧
      (n = 0 ∨ n+x.alreadyUsed ≤ maximum) ∧ (n = x.proposed ∨ maximum ≤ n+x.alreadyUsed) ∧
      v = .ordinary n)

theorem administrative_limit (x : BlackLung) (v : Outcome Nat) :
    remaining x = v ↔ Budget x v := by
  have unique (a b c n : Nat) : n ≤ a ∧ (n = 0 ∨ n+b ≤ c) ∧ (n = a ∨ c ≤ n+b) ↔
      n = min a (c-b) := by omega
  have budget (n : Nat) := unique x.proposed x.alreadyUsed (ceiling x.office) n
  simp [remaining,Budget,←and_assoc] at *
  grind

def blackLung := rule Budget remaining administrative_limit ⟨2026,.treasury,true,310000,57000⟩

structure Superfund where
  fiscalYearEnding : Nat
  freeAtEndSeptember2025 : Nat
  deriving Repr, ToJson, FromJson

structure Entries where
  existingTrust : Nat
  generalRevenues : Nat
  inspectorGeneral : Nat
  scienceAndTechnology : Nat
  remainderOfHeading : Nat
  transfersAvailableThrough : Date
  deriving Repr, ToJson, DecidableEq

def source (q : Superfund) : Outcome Entries :=
  if q.fiscalYearEnding != 2026 then .outside else
  let trust := min q.freeAtEndSeptember2025 282749000
  .ordinary ⟨trust,282749000-trust,11328000,17607000,
     282749000-11328000-17607000,⟨2027,9,30⟩⟩

def Accounts (q : Superfund) (v : Outcome Entries) :=
  (q.fiscalYearEnding ≠ 2026 ∧ v = .outside) ∨ (q.fiscalYearEnding = 2026 ∧ ∃ a b remaining,
    a+b = 282749000 ∧ a ≤ q.freeAtEndSeptember2025 ∧ (a = q.freeAtEndSeptember2025 ∨ b = 0) ∧
    remaining+11328000+17607000 = a+b ∧ v = .ordinary ⟨a,b,11328000,17607000,remaining,⟨2027,9,30⟩⟩)

theorem same_total (x : Superfund) (v : Outcome Entries) : source x = v ↔ Accounts x v := by
  by_cases h : x.fiscalYearEnding = 2026
  · simp only [source,Accounts,h,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
      ne_eq,not_true_eq_false,false_and,true_and,false_or]
    let a := min x.freeAtEndSeptember2025 282749000
    constructor
    · intro e
      refine ⟨a,282749000-a,253814000,?_,?_,?_,?_,e.symm⟩ <;> unfold a <;> omega
    · rintro ⟨m,n,r,one,two,three,four,rfl⟩
      congr 2 <;> omega
  · simp [source,Accounts,h]
    exact eq_comm

def cleanup := rule Accounts source same_total ⟨2026,135000000⟩
end TaxLaw.CheckPublicAppropriations
