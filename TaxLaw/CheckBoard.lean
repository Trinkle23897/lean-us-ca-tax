import TaxLaw.StatutoryCheck

namespace TaxLaw.CheckBoard
open StatutoryCheck Lean

/-- Government Code §15600(b)(1)–(8). Paragraph (c) was limited to the
    2018–19 fiscal year. No other fiscal year is inferred from it. -/
inductive Duty where
  | localPropertyArtXIII11 | equalizationArtXIII18 | utilitiesArtXIII19
  | insurerAssessment | alcoholArtXX22 | welfareOrVeterans | ownership480_1or2 | taxRateAreas
  | appealsHearing15672 | otherFormerBoardDuty | unsure
  deriving DecidableEq, Repr, ToJson, FromJson

inductive Term where
  | board | boardItself | meetingAsPublicBody | executiveDirector | executiveOfficer
  deriving DecidableEq, Repr, ToJson, FromJson

inductive Office where
  | stateBoardOfEqualization | officeOfTaxAppeals | cdtfa | directorOfCdtfa
  deriving DecidableEq, Repr, ToJson

structure Question where
  phrase : Term
  duty : Duty
  contextRequiresDifferentConstruction : Bool
  deriving Repr, ToJson, FromJson

def Retained (d : Duty) : Prop :=
  d ∈ [.localPropertyArtXIII11,.equalizationArtXIII18,.utilitiesArtXIII19,.insurerAssessment,
       .alcoholArtXX22,.welfareOrVeterans,.ownership480_1or2,.taxRateAreas]

def interpretation (q : Question) : Outcome Office :=
  if q.contextRequiresDifferentConstruction || q.duty == .unsure then
    .needs "Identify the transferred or retained authority and the governing context."
  else match q.phrase, q.duty with
    | .board,.otherFormerBoardDuty => .ordinary .cdtfa
    | .board,.appealsHearing15672 => .special .officeOfTaxAppeals
    | .board,_ => .special .stateBoardOfEqualization
    | .boardItself,.otherFormerBoardDuty | .meetingAsPublicBody,.otherFormerBoardDuty => .ordinary .cdtfa
    | _,.otherFormerBoardDuty => .ordinary .directorOfCdtfa
    | _,_ => .outside

def Meaning (q : Question) (v : Outcome Office) : Prop :=
  let known := ¬q.contextRequiresDifferentConstruction ∧ q.duty ≠ .unsure
  (¬known ∧ v = .needs "Identify the transferred or retained authority and the governing context.") ∨
  (known ∧ ((q.phrase = .board ∧ Retained q.duty ∧ v = .special .stateBoardOfEqualization) ∨
    (q.phrase = .board ∧ q.duty = .appealsHearing15672 ∧ v = .special .officeOfTaxAppeals) ∨
    (q.duty = .otherFormerBoardDuty ∧
      ((q.phrase ∈ [.board, .boardItself, .meetingAsPublicBody] ∧ v = .ordinary .cdtfa) ∨
       (q.phrase ∈ [.executiveDirector, .executiveOfficer] ∧ v = .ordinary .directorOfCdtfa))) ∨
    (q.phrase ≠ .board ∧ (Retained q.duty ∨ q.duty = .appealsHearing15672) ∧ v = .outside)))

theorem transfers (q : Question) (v) : interpretation q = v ↔ Meaning q v := by
  rw [eq_comm]
  by_cases h : q.contextRequiresDifferentConstruction
  · simp [interpretation, Meaning, h]
  · cases e : q.duty <;> cases u : q.phrase <;>
      simp [interpretation,Meaning,Retained,h,e,u]

def run (simple : Bool) (q : Question) :=
  if (q.phrase == .board) == simple then interpretation q else Outcome.outside

def Law (simple : Bool) (q : Question) (v : Outcome Office) : Prop :=
  (simple ↔ q.phrase = .board) ∧ Meaning q v ∨
  ¬(simple ↔ q.phrase = .board) ∧ v = .outside

theorem authority (simple : Bool) (q : Question) (v) : run simple q = v ↔ Law simple q v := by
  cases simple <;> simp [run,Law,← transfers] <;> grind

def board (simple : Bool) : Rule :=
  let sample : Question := if simple then ⟨.board,.insurerAssessment,false⟩
    else ⟨.executiveOfficer,.otherFormerBoardDuty,false⟩
  rule (Law simple) (run simple) (authority simple) sample

end TaxLaw.CheckBoard
