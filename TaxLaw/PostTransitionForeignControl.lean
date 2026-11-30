import TaxLaw.AttributionForForeignCompanies

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
def foreign951BRows (x : AttributionBlocks) : List Finding :=
  let prospective := x.begins.year == 2026
  let applies := special951B x
  let branch := fun s => [CodeConstructionLaw.clause (attributionComplete x) (!applies) (Effect.instruction s)]
  let both := attributedShare x true
  [branch "Special foreign-controlled inclusion regime." ++
      instructionIf (!prospective && x.begins.valid2025) "P.L. 119-21 §70353(d) starts this regime for foreign years beginning after 2025." ++
      reviewIf (!attributionComplete x) "Verify attribution.",
   branch "Apply substituted subpart rules except §§951A, 951(b) and 957.",
   branch "Substitute the foreign-controlled U.S. shareholder.",
   branch "Substitute the foreign-controlled foreign corporation.",
   branch "Extend §951A and any prescribed provisions.",
   branch "Include this shareholder in tested-income rules.",
   branch "Include this company in tested-income rules.",
   fractionFinding applies both,
   branch "More than half by vote or value.",
   branch "Apply downward attribution for this test.",
   branch "Company outside ordinary §957 control.",
   branch "Use special shareholders in testing the company.",
   branch "Restore foreign downward attribution for the company test.",
   branch "Apply implementing guidance.",
   branch "Check other provisions and required information.",
   branch "Check PFIC coordination."]
def commonForeignParent (year : Nat) : AttributionBlocks :=
  {begins := ⟨year,1,1⟩,direct := ⟨2,100⟩,throughCompany := ⟨0,1⟩,companyOwns := ⟨0,1⟩,
   additionalFromNonresidentFamily := ⟨0,1⟩,additionalDownFromNonUS := ⟨98,100⟩,
   noDuplicateBlocksOrOtherAttribution := true}
def islandShareholder (active : Nat) : OwnershipStatus :=
  {companyJurisdiction := .guamSamoaMarianas,individualBonaFideResidentForException := true,
   islandSourceOrConnectedThreeYears := ⟨80,100⟩,activeBusinessInIslands := ⟨active,100⟩,
   dailyUnion := [Overseas.percentOwned 26],uncoveredPremiumShare := ⟨76,100⟩,
   completeDisjointDailyHoldingsAndRiskClasses := true}
theorem possession_and_insurance_border :
    classification957 (islandShareholder 50) = some (false,false,true) ∧
    classification957 (islandShareholder 49) = some (true,false,true) := by constructor <;> decide +kernel
theorem foreign_parent_switch :
    Overseas.controlled (asEquity (normalShare (commonForeignParent 2025))) = true ∧
    special951B (commonForeignParent 2025) = false ∧
    Overseas.controlled (asEquity (normalShare (commonForeignParent 2026))) = false ∧
    special951B (commonForeignParent 2026) = true ∧
    directIndirect (commonForeignParent 2025) = directIndirect (commonForeignParent 2026) := by
  refine ⟨?_,?_,?_,?_,rfl⟩ <;> decide +kernel
theorem special_excluded_2025 (x : AttributionBlocks) (h : x.begins.year = 2025) :
    special951B x = false := by simp [special951B,Overseas.foreignControlled,h]
end TaxLaw.CorporateEarningsLaw
