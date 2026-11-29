import TaxLaw.ScopeUse
namespace TaxLaw.Subclauses
open Lean
def reachPlace (i : Nat) (path : List String) : Place :=
  ⟨"US:22","aa3e413c4b95063b4ebe978100a6825081ddbf23feb51d0c493e784bc59b75c0",i,path⟩
def scope1 : Heading :=
  ⟨reachPlace 1 ["b"],4,"",⟨.forPurposes,.sectionLaw,none⟩,.prose,"the term “qualified individual” means any individual—"⟩
def scope4 : Heading :=
  ⟨reachPlace 4 ["c"],23,"",⟨.forPurposes,.subsection,some "a"⟩,.dash,""⟩
def scope14 : Heading :=
  ⟨reachPlace 14 ["c", "2", "B", "iii"],15,"",⟨.forPurposes,.subparagraph,none⟩,.prose,"the term “disability income” means the aggregate amount includable in the gross income of the individual for the taxable year under section 72 or 105(a) to the extent such amount constitutes wages (or payments in lieu of wages) for the period during which the individual is absent from work on account of permanent and total disability."⟩
def scope22 : Heading :=
  ⟨reachPlace 22 ["c", "3", "B"],23,"",⟨.forPurposes,.subparagraph,some "A"⟩,.prose,"any amount treated as a social security benefit under section 86(d)(3) shall be treated as a disability benefit received under title II of the Social Security Act."⟩
def scope28 : Heading :=
  ⟨reachPlace 28 ["e"],32,"",⟨.forPurposes,.sectionLaw,none⟩,.dash,""⟩
def disabilityTerm : Quoted.Piece := .definition ⟨"disability income",.means,"the aggregate amount includable in the gross income of the individual for the taxable year under section 72 or 105(a) to the extent such amount constitutes wages (or payments in lieu of wages) for the period during which the individual is absent from work on account of permanent and total disability"⟩
def place0 := reachPlace 0 ["a"]
def place10 := reachPlace 10 ["c", "2", "B", "i"]
def place12 := reachPlace 12 ["c", "2", "B", "ii", "I"]
def place13 := reachPlace 13 ["c", "2", "B", "ii", "II"]
def place32 := reachPlace 32 ["f"]

def disabilityCatalog := [scope1,scope4,scope14,scope22,scope28]
def requestAt (bridge : Place) (agreed : Option Bool) : Path :=
  ⟨scope14.source,place0,[⟨scope14,bridge,agreed⟩,⟨scope4,place0,agreed⟩]⟩
def defineIncome (q : Path) (yes : Bool := true) : IndexedUse :=
  ⟨disabilityCatalog,⟨q,some (disabilityTerm,.definition "disability income" (some yes))⟩⟩
def skipped := defineIncome ⟨scope14.source,place0,[⟨scope4,place0,true⟩]⟩
def tooFar := defineIncome ⟨scope14.source,place0,[⟨scope14,place0,true⟩]⟩

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
theorem one_under65 (yes : Bool) :
    (scopeUse (defineIncome (requestAt place10 true) yes)).localInference =
      some (.resolved (.member yes)) := by cases yes <;> decide +kernel
theorem both_under65 (yes : Bool) :
    (scopeUse (defineIncome (requestAt place12 true) yes)).localInference =
      some (.resolved (.member yes)) := by cases yes <;> decide +kernel
theorem one_older (yes : Bool) :
    (scopeUse (defineIncome (requestAt place13 true) yes)).localInference =
      some (.resolved (.member yes)) := by cases yes <;> decide +kernel
theorem no_bypass :
    (scopeUse skipped).localInference = some .review ∧
    (scopeUse tooFar).localInference = some .review ∧
    (scopeUse (defineIncome (requestAt place12 none))).localInference = some .review := by decide +kernel
end TaxLaw.Subclauses
