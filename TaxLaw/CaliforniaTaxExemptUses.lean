import TaxLaw.StateAcknowledgmentAndWithdrawal

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open EntityIncomeLaw

def profitAsOnlyClaim (p : ConductingProfits) : List Finding :=
  let denied := feeder true p
  [instructionIf denied "Passing all profits to exempt organizations is insufficient.",
   instructionIf (denied && p.businessConductedSeparately) "Separate business. Include federally exempt recipients.",
   instructionIf (p.primaryPurposeTradeForProfit && p.recipients.all (·.exemptHere501Or23701))
     "Test the primary-purpose claim using §23701.",
   instructionIf p.rentsExcludedHere512b3Or23732 "§23732 rent exception."]

def serviceOfHospitals (x : CentralServices) : List Finding :=
  let h := healthCoop true x
  [instructionIf h.1 "Treat the hospital cooperative as exclusively charitable.",
   instructionIf h.1 "Classify under §23701d.",
   instructionIf h.2 "Covered §23701 exemption.",
   instructionIf (x.services.contains .laundry) "Laundry is permitted.",
   instructionIf (x.distinctExclusiveRecipients.contains .usCaOrLocalOrInstrumentality)
     "United States, California, local subdivisions and their agencies qualify." ++
     instructionIf (x.distinctExclusiveRecipients.contains .otherStateDCOrPossessionOrInstrumentality)
       "Outside public hospital fails this substituted governmental category.",
   instructionIf h.2 "Treat as a hospital under §23736(e)."]

def nurseryStatus (p : Nursery) : List Finding :=
  let y := (educationalCare true p).1
  [instructionIf y "Child care deemed educational.",
   instructionIf y "Use §23701d charitable classification.",
   instructionIf true "No estate or gift tax incorporation."]

def charityAdvocacy (x : ElectoralPeriod × TaxExempt.Years) : List Finding :=
  let elect := statuteInEffect x.1
  let r := (electionResult x.2).filter (fun _ => elect)
  [instructionIf elect "Apply §501(h) expense test." ++
     centsIf r.isSome ((r.map (·.currentNontaxableCents)).getD 0) ++
     reviewIf (elect && r.isNone) "Establish four years of eligible expense history and any group adjustment.",
   instructionIf (r.any (·.denialTriggerUSCA)) "Expense ceiling failure precludes §23701 exemption.",
   instructionIf (r.any (!·.denialTriggerUSCA)) "§23701d charity passes the elected lobbying test."]

def lostCharityStatus (x : LobbyLoss) : List Finding :=
  let bar := politicalBar x
  [instructionIf bar "§504 bar applies.",
   instructionIf bar "§23701 exemption barred in the replacement class.",
   instructionIf x.onceExemptOrDeterminedExemptClass3 "Prior §23701d organization." ++
     instructionIf x.disqualified501h5ImmediatelyBeforeFirstLoss "Disqualified organization exception.",
   instructionIf bar "Cannot qualify under §23701f."]

def welfareBenefitsPlan (x : BenefitPlan) : List Finding :=
  let r := benefits true x
  [instructionIf r.discriminationPrecludesExemption "Employer plan fails nondiscrimination. Deny state exemption.",
   instructionIf (underPlan true x && x.acceptedCollectiveAgreementAndGoodFaith)
     "Accepted collective bargaining dispenses with the plan test.",
   instructionIf (x.filed505cNotice && r.noticeRuleSatisfied) "FTB received the §505(c) duplicate as prescribed." ++
     instructionIf (!r.noticeRuleSatisfied) "Provide FTB the notice at the same time and in the same manner."]

def exemptAdvocacyLevy (s : JointAdvocacy) : List Finding :=
  [instructionIf true "Apply definitions, limits and group rules of §4911.",
   amountIf true 0 ++ instructionIf true "No §4911(a)(1) state excise.",
   optionalAmount (additionalLobbying true s) ++
     instructionIf (limitedGroup s) "Include the State Legislature for limited group attribution."]

def cityEfforts (grass : Nat) : ElectoralPeriod × TaxExempt.Years :=
  (⟨.support509a2,false,some 20200101,none,20250101,20251231⟩,TaxExempt.meetsCeiling grass)

theorem laundry_qualified_only_in_state_route :
    admitsCoop false (cleanedSheets true) = false ∧
    admitsCoop true (cleanedSheets true) = true := by decide +kernel

theorem excess_grassroots_can_cost_state_exemption :
    (TaxExempt.limits (cityEfforts 37500).2).denialTriggerUSCA = false ∧
    (TaxExempt.limits (cityEfforts 37501).2).denialTriggerUSCA = true ∧
    (TaxExempt.limits (cityEfforts 37501).2).stateExciseCents4911 = 0 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
