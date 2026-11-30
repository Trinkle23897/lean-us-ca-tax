import TaxLaw.SwitchingCaliforniaResearchMethods

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open ExpenseLaw

def researchRateHistory (y : Nat) : List Finding :=
  let years := fun (valid : Bool) (a b : Nat) =>
    [countIf valid y,ratioIf valid a 100,ratioIf valid b 100]
  years (1987 ≤ y && y < 1997) 8 12 ++ years (1997 ≤ y && y < 1999) 11 24 ++
    years (y == 1999) 12 24 ++ years (2000 ≤ y) 15 24

def stateCorporationResearchRows (x : StateLabExpenses) : List Finding :=
  let earned := creditedResearchCA x
  let use := postedResearchCA x
  let y := x.year
  let q := researchQRECA x
  let h := q.getD ⟨0,0,0,0⟩
  let b := eligibleBasicCA x
  let paid := basic41 .caCorp b
  let deny := fun (cause : Bool) => amountIf cause b.money ++ instructionIf cause "Exclude from basic research."
  let valid := 1987 ≤ y
  let check := instructionIf valid
  let mode := chosenLabCredit y x.election
  let incremental := mode == some .incremental && 2000 ≤ y
  let bases := stateLabBands h.current x.meanGrossGoodsDeliveredHere
  let asc := mode == some .simplified && q.isSome
  let short := Research.noPrior h
  [stateCreditBasis true ++ optionalAmount (grossLabCredit x) ++ optionalAmount (earned.map (·.earned)) ++
    reviewIf (valid && earned.isNone) "Confirm proper election, §6378 exclusions and rates for pre-2000 alternative elections."] ++
  researchRateHistory y ++
  [amountIf valid ((x.costsExcludingBasic.filter (fun z => qualifiedInquiry true z.inquiry)).map (·.exemption6378)).sum,
   optionalAmount (q.map (·.current)),
   amountIf valid paid.basicOnly ++ amountIf valid paid.contractPortion,
   deny (!b.basicOrAppliedResearchCalifornia),
   deny b.socialSciencesArtsOrHumanities,
   deny (b.commercialStyleOrMineralExploration && !x.exploration),
   deny x.exploration,
   countIf (researchTradeCA x) x.sic1987,
   instructionIf (researchTradeCA x && x.hospitalOwnedByUniversity) "Accept §170(b)(1)(A)(iii) organization owned by §3304(f) institution.",
   instructionIf (researchTradeCA x && x.qualifyingCharitableResearchHospital) "Accept charitable hospital with qualifying ownership and NCI status.",
   check "Apply §23609(e) industry definitions.",
   instructionIf x.biopharmaceuticals "Biopharmaceutical research under §23609(e)(2)(A).",
   instructionIf x.otherBiotech "Other specified biotechnology research under §23609(e)(2)(B).",
   awardUse use none,
   instructionIf (y ≥ 1998) "Use state Part 10 or Part 11 exemption for consortium.",
   instructionIf incremental "Frozen §41(c)(4) before 2025.",
   shareIf incremental (149*bases.1) 10000000,
   shareIf incremental (198*bases.2.1) 10000000,
   shareIf incremental (248*bases.2.2) 10000000,
   instructionIf (1998 ≤ y && y < 2025) "AIC election continues until 2025 or FTB-approved revocation.",
   instructionIf asc "Use alternative simplified credit.",
   amountIf (asc && !short) (Research.asc true h),
   amountIf (asc && short) (Research.asc true h),
   instructionIf (y ≥ 2025) "AIC has ended. ASC elections continue until FTB-approved revocation.",
   amountIf valid x.meanGrossGoodsDeliveredHere ++ check "Ordinary customer sales delivered in California regardless of FOB.",
   check "Exclude §41(h) payroll offset.",
   optionalAmount x.section41gRoom,
   check "Disregard final sentence of §41(g).",
   awardUse (use.filter (fun _ => x.section41gRoom.isSome)) none ++ check "Test §41(g) capacity again each succeeding year.",
   check "No §41(a)(3) energy credit.",
   check "Exclude §41(b)(3)(D) enhanced contractor rate.",
   check "Disregard §41(f)(6) energy consortium definition."]

theorem mandatory_new_choice :
    grossLabCredit (labElectionChange none) = none ∧
    grossLabCredit (labElectionChange (some .incremental)) = none ∧
    grossLabCredit (labElectionChange (some .simplified)) = some 15666 := by decide +kernel

theorem zero_qre_and_s_corporation :
    grossLabCredit {(labElectionChange (some .simplified)) with priorQRE := (0,40000,30000)} = some 15209 ∧
    (postedResearchCA {(labElectionChange (some .simplified)) with taxpayer := .sCorp}).map (·.used) = some 227 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
