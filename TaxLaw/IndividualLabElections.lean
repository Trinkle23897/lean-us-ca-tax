import TaxLaw.RepresentedWorkersAndStudios
import TaxLaw.SwitchingCaliforniaResearchMethods

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open CorporateEarningsLaw ExpenseLaw

structure PersonalResearch where
  year : Nat
  election : ResearchElectionCA
  costs : List QualifiedCost
  priorQRE : Nat × Nat × Nat
  fixedBaseBP : Nat
  averageReceiptsGoodsDeliveredInState : Nat
  timelyReduced : Bool
  room : Nat
  limit41g : Option Nat
  unusedBeforeYear : Nat
  deriving Repr,ToJson,FromJson

/-- Only QREs enter the shared calculator. Personal returns omit the
    corporate basic research credit and use the personal election percentage. -/
def personalResearchTerms (x : PersonalResearch) : StateLabExpenses :=
  ⟨x.year,x.election,.regular,false,x.timelyReduced,x.costs,{grossBasic false with eligibleCorporation:=false,money:=0},
   false,0,false,false,false,false,x.priorQRE,x.fixedBaseBP,x.averageReceiptsGoodsDeliveredInState,x.room,x.limit41g⟩

def personalResearchCredit (x : PersonalResearch) : Option Research.Coordination := do
  let amount ← grossLabCredit (personalResearchTerms x)
  if x.timelyReduced && x.year != 2025 then none
  else some (Research.coordinate 1230 ⟨amount,x.timelyReduced⟩)

def appliedLabCredit (x : PersonalResearch) (earned : Nat) :=
  let total := earned + x.unusedBeforeYear
  let claimed := min total (min x.room (x.limit41g.getD x.room))
  (claimed,total-claimed)

theorem next_year_retests_research (x : PersonalResearch) (earned cap : Nat) (g : x.limit41g=some cap) :
    let r := appliedLabCredit x earned
    r.1 ≤ cap ∧ r.1 ≤ x.room ∧ r.1+r.2 = x.unusedBeforeYear+earned := by
  simp only [appliedLabCredit,g,Option.getD_some]
  omega

def individualResearchLines (x : PersonalResearch) : List EstimateLine :=
  let q := personalResearchTerms x
  let y := x.year
  let a := y≥1987
  let mode := chosenLabCredit y x.election
  let h := researchQRECA q
  let v := h.getD ⟨0,0,0,0⟩
  let amount := personalResearchCredit x
  let ok := amount.isSome
  let earn := ((amount.map (·.earned)).getD 0)
  let use := appliedLabCredit x earn
  let inc := ok && mode == some .incremental
  let asc := ok && mode == some .simplified
  let r := stateLabBands v.current x.averageReceiptsGoodsDeliveredInState
  let fraction := fun (b : Bool) n d => [clause b False (Effect.rate n d)]
  let band := fun n k => [clause inc False (Effect.fractionalDollars (n*k) 10000000)]
  let directions := taxLine a
  [baseLine ok earn ++ baseLine ok use.1 ++ missingEstimate (a && !ok)
      "Verify election, earlier-year rates and eligible cost amounts",
   fraction (a && y<1997) 8 100, fraction (y==1997 || y==1998) 11 100,
   fraction (y==1999) 12 100, fraction (y≥2000) 15 100,
   directions "Exclude section 41(a)(2) basic credit",baseLine (a && h.isSome) v.current,
   baseLine ok use.2,
   baseLine (a && h.isSome) ((x.costs.filter fun z => qualifiedInquiry true z.inquiry).map (·.exemption6378)).sum,
   taxLine (y≥1998) "Consortium exemption under Part 10 or 11",
   taxLine inc "Incremental method under 2015 law", band 149 r.1,band 198 r.2.1,band 248 r.2.2,
   taxLine (1998≤y && y<2025) "AIC continues until consent or 2025",
   taxLine asc "Alternative simplified method",
   baseLine (asc && !Research.noPrior v) (Research.asc true v),
   baseLine (asc && Research.noPrior v) (Research.asc true v),
   taxLine (y≥2025) "ASC continues until FTB-approved revocation" ++
     missingEstimate (y≥2025 && x.election.former==some .incremental && mode.isNone) "Elect regular or simplified after AIC",
   baseLine a x.averageReceiptsGoodsDeliveredInState,directions "Exclude payroll offset",
   baseLine (a && x.limit41g.isSome) (x.limit41g.getD 0),directions "Omit final sentence of section 41(g)",
   baseLine (ok && x.limit41g.isSome) use.2 ++ directions "Retest limitation annually",
   directions "Exclude energy credit",directions "Exclude enhanced contractor percentage",
   directions "Exclude energy consortium provision"]

def labIndividual (choice : Option LabMethod) : PersonalResearch :=
  let t := labElectionChange choice
  ⟨2025,t.election,t.costsExcludingBasic,t.priorQRE,340,600000,false,901,some 600,0⟩

theorem no_default_after_incremental :
    (personalResearchCredit (labIndividual none)).isNone ∧
    (personalResearchCredit (labIndividual (some .regular))).map (·.earned) = some 3203 ∧
    (personalResearchCredit (labIndividual (some .simplified))).map (·.earned) = some 681 ∧
    appliedLabCredit (labIndividual (some .simplified)) 681 = (600,81) := by decide

end TaxLaw.IncomeDeductionsLaw
