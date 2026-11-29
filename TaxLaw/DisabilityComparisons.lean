import TaxLaw.PensionReturn
namespace TaxLaw.Subclauses
open Lean
def diagnosed (confirmed : Bool) : FindingR :=
  ⟨true,true,true,false,12,.prior1983OrBeforeOrSignedLineB confirmed⟩
def pensionOf (n : Nat) : AdultR :=
  ⟨58,some (diagnosed true),false,[⟨n,.annuity72,true,true,false,false⟩],[]⟩
def jesse : AnnualR :=
  let u := {pensionOf 15900 with excluded := [⟨true,.titleII,false,false,false,700⟩]}
  ⟨u,none,.single,false,false,16000,⟨26,0,0,0⟩⟩
def mixedCouple (income : Nat) : AnnualR :=
  ⟨{pensionOf income with ageAtClose:=63},some ⟨67,none,false,[],[]⟩,.mfj,false,false,0,⟨0,0,0,0⟩⟩
theorem instructions_2025 :
    (consideredR jesse).credit? = some 8 ∧
    (consideredR (mixedCouple 4000)).filingInstructions.allowableInitial = 7500 := by decide +kernel
-- Isolate the worksheet with explicit tax capacity. This is a
-- counterexample on worksheet inputs, not a claim of connected AGI.
def twoYounger : AnnualR :=
  ⟨pensionOf 8000,some (pensionOf 0),.mfj,false,false,9000,⟨2000,0,0,0⟩⟩
theorem joint_readings :
    (consideredR twoYounger).literal.allowed = 1125 ∧
    (consideredR twoYounger).filingInstructions.allowed = 750 ∧
    (consideredR twoYounger).credit? = none := by decide +kernel
def w2R (leaveOnly certified : Bool) (ss : Nat) : DisabilityHome :=
  let pay := if leaveOnly then 0 else 5000
  ⟨⟨58,some (diagnosed certified),pay,5000-pay⟩,none,12000,ss⟩
def w2Older : DisabilityHome := ⟨⟨65,none,0,5000⟩,none,12000,0⟩
theorem change_purpose (v : Nat) :
    disabilityBase (w2R true true v) = disabilityBase (w2R false true v) ∧
    (w2R true true v).worker.person.income = 0 ∧
    (w2R false true v).worker.person.income = 5000 := by exact ⟨rfl,rfl,rfl⟩
end TaxLaw.Subclauses
