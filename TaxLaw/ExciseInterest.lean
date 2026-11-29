import TaxLaw.SpecialCompromise
namespace TaxLaw.ElectronicExcise
open SourceReading Procedure Merchants Lean
inductive Program where
 | tobacco | alcohol | timber | energy | phone | hazard | waste | oil | tank | feeCollect | diesel | motor | useFuel
 deriving ToJson,FromJson,Repr,DecidableEq
def avgThreshold (averageCents : Nat) := decide (averageCents≥2000000)
def covers (p : Program) (prepay deficiencyOrEstimate jeopardy : Bool) :=
 !deficiencyOrEstimate && (!jeopardy || p==.energy || p==.phone) &&
 (!prepay || p==.motor || p==.hazard)
structure Daily where
 part : Program
 electronic : Bool
 prepayment : Bool
 deficiencyOrEstimate : Bool
 jeopardy : Bool
 allPenaltiesRelieved : Bool
 adjustedOnRequest : Bool
 inequitable : Bool
 original : Date
 complete : Date
 nonbusinessHolidays : List Date
 deriving ToJson,FromJson,Repr
def nextWeekday (s : Daily) := TraderRights.businessAfter s.original 1 s.nonbusinessHolidays
def convert (s : Daily) :=
 s.electronic && covers s.part s.prepayment s.deficiencyOrEstimate s.jeopardy &&
 s.allPenaltiesRelieved && s.adjustedOnRequest && s.inequitable &&
 nextWeekday s==some s.complete
def yearBP (debit : Bool) (m : Nat) :=
 if debit then (if m≤6 then 1100 else 1000) else if m≤6 then 500 else 400
def dailyRates (s : Daily) :=
 (List.range (civilDay s.complete-civilDay s.original)).map fun n =>
   yearBP true (California.Statute.plusDays (n+1) s.original).month
theorem conversion_requires_full_relief (s : Daily) (h : convert s=true) :
 s.allPenaltiesRelieved=true ∧ s.electronic=true ∧ s.adjustedOnRequest=true ∧
 nextWeekday s=some s.complete := by simp only [convert,Bool.and_eq_true,beq_iff_eq] at h; grind
theorem calendar_days (s : Daily) :
 (dailyRates s).length=civilDay s.complete-civilDay s.original := by simp [dailyRates]
def monthEnd (d : Date) := months ⟨d.year,1,31⟩ (d.month-1)
def monthRates (debit : Bool) (first last : Date) :=
 (List.range (last.month-first.month)).map (fun i => yearBP debit (first.month+i+1))
structure Interest where
 lateDays : Nat
 annualRatesBP : List Nat
 daily : Bool
 cents : Nat
 deriving ToJson,Repr,DecidableEq
def interest (s : Daily) (principal : Nat) : Except String Interest := do
 if !s.original.valid2025 || !s.complete.valid2025 || !s.nonbusinessHolidays.all (·.valid) ||
   nextWeekday s==none then throw "Verify dates, applicable interest periods and all state holidays."
 if s.complete.stamp≤s.original.stamp then return ⟨0,[],false,0⟩
 let oneDay := convert s
 if !oneDay && monthEnd s.original != s.original then
   throw "Only month-end due dates implemented for monthly interest."
 let rates := if oneDay then dailyRates s else monthRates true s.original s.complete
 return ⟨civilDay s.complete-civilDay s.original,rates,oneDay,Insurers.simpleCents principal oneDay rates⟩
def dailySpecial_30281_5 : Article "CA:30281.5" :=
  ⟨direct (fun d : Daily => d.part==Program.tobacco) convert⟩
def dailySpecial_32252_5 : Article "CA:32252.5" :=
  ⟨direct (fun d : Daily => d.part==Program.alcohol) convert⟩
def dailySpecial_38451_5 : Article "CA:38451.5" :=
  ⟨direct (fun d : Daily => d.part==Program.timber) convert⟩
def dailySpecial_40101_5 : Article "CA:40101.5" :=
  ⟨direct (fun d : Daily => d.part==Program.energy) convert⟩
def dailySpecial_41095_5 : Article "CA:41095.5" :=
  ⟨direct (fun d : Daily => d.part==Program.phone) convert⟩
def dailySpecial_43155_5 : Article "CA:43155.5" :=
  ⟨direct (fun d : Daily => d.part==Program.hazard) convert⟩
def dailySpecial_45153_5 : Article "CA:45153.5" :=
  ⟨direct (fun d : Daily => d.part==Program.waste) convert⟩
def dailySpecial_46154_5 : Article "CA:46154.5" :=
  ⟨direct (fun d : Daily => d.part==Program.oil) convert⟩
def dailySpecial_50112_1 : Article "CA:50112.1" :=
  ⟨direct (fun d : Daily => d.part==Program.tank) convert⟩
def dailySpecial_55042_5 : Article "CA:55042.5" :=
  ⟨direct (fun d : Daily => d.part==Program.feeCollect) convert⟩
def dailySpecial_60207_5 : Article "CA:60207.5" :=
  ⟨direct (fun d : Daily => d.part==Program.diesel) convert⟩
def dailySpecial_7655_5 : Article "CA:7655.5" :=
  ⟨direct (fun d : Daily => d.part==Program.motor) convert⟩
def dailySpecial_8876_5 : Article "CA:8876.5" :=
  ⟨direct (fun d : Daily => d.part==Program.useFuel) convert⟩
end TaxLaw.ElectronicExcise
