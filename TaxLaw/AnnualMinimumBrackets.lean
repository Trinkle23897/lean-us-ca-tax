import TaxLaw.OptionsAcrossReturns
namespace TaxLaw.MinimumLaw
open Lean
open TaxCode.Individual
inductive Schedule where
 | estateTrust | living (status : Filing)
 deriving Repr,DecidableEq,ToJson,FromJson
structure Band where
 basic : Int
 begins : Int
 step : Int
 -- The exemption falls by one dollar for each "step" dollars
 -- above the threshold. 4 in 2025 and 2 in 2026.
 breakpoint : Int
 deriving Repr,DecidableEq,ToJson
def figures (next : Bool) (s : Schedule) : Band :=
 match next,s with
 | false,.estateTrust => ⟨30700,102500,4,239100⟩
 | false,.living f => ⟨C.amtExemption f,C.amtThreshold f,4,C.amtBreak f⟩
 | true,.estateTrust => ⟨31400,104800,2,244500⟩
 | true,.living .mfs => ⟨70100,500000,2,122250⟩
 | true,.living .mfj | true,.living .qss => ⟨140200,1000000,2,244500⟩
 | true,.living _ => ⟨90100,500000,2,244500⟩
def federalParameters (old : Bool) (p : Nat × Schedule) : Option Band :=
 if p.1==2025 then some (figures false p.2)
 else if !old && p.1==2026 then some (figures true p.2) else none
theorem effective_after_2025 (old : Bool) (p : Nat × Schedule) (v : Band) :
 federalParameters old p=some v ↔
   (p.1=2025 ∧ v=figures false p.2) ∨ (¬old ∧ p.1=2026 ∧ v=figures true p.2) := by
 unfold federalParameters;grind
def phaseEnd (b : Band) := b.begins+b.step*b.basic
/-- Verify all the complete-phaseout entries independently of
    the forward calculation against Rev. Procs. 2024-40 and 2025-32. -/
def publishedEnd (next : Bool) (s : Schedule) : Int :=
 match s with
 | .estateTrust => if next then 167600 else 225300
 | .living .mfs => if next then 640200 else 900350
 | .living .mfj | .living .qss => if next then 1280400 else 1800700
 | .living _ => if next then 680200 else 978750
theorem full_phaseout_tables (next : Bool) (s : Schedule) :
 let b:=figures next s
 0<b.basic ∧ (b.step=2 ∨ b.step=4) ∧ phaseEnd b=publishedEnd next s := by
 cases s with
 | estateTrust => cases next <;>decide +kernel
 | living f => cases f <;> cases next <;>decide +kernel
def adjustCPI25 (k : Nat) := (k*103+50)/100
theorem all_state_filings (f : Filing) :
 let old:=Minimum.limits2024 true f
 California.amtParams f=((adjustCPI25 old.1:Int),(adjustCPI25 old.2:Int)) := by
 cases f <;> decide +kernel
end TaxLaw.MinimumLaw
