import TaxLaw.Households

namespace TaxLaw.Cases
open Personal
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def result (x : Input) := (Personal.calculate x).toOption

/-- The two distinct examples from IRS i6251 (2025), lines 2i and 2k. -/
theorem irs_acquire :
    (ISO.calculate (exercise 2025 10 25 100)).toOption.map
      (fun s => (s.exerciseAddition, s.heldRegularBasis, s.heldAMTBasis)) =
      some (1500,1000,2500) := by decide +kernel

theorem irs_dispose :
    (result isoBoth).map (fun s =>
      (s.events.amounts.compensation, s.events.amounts.regular.long,
       s.events.amounts.alternative, s.events.disposition2k)) =
      some (65000, 50000, ⟨-25000,-40000⟩, -118000) := by decide +kernel

theorem iso_cotax :
    (result baseline).map Output.netTax = some 18511 ∧
    (result isoHeld).map (fun s => (s.federal.line.amt,s.california.amt,s.netTax)) =
      some (69095,17212,104818) := by decide +kernel

theorem disqualifying_year :
    (result isoSold).map (fun s =>
      (s.events.option.exerciseAddition, s.events.amounts.compensation, s.federal.line.agi,
       s.federal.line.additionalMedicare, s.events.disposition2k)) = some (0,180000,280000,0,0) :=
    by decide +kernel

theorem election_deadline :
    (ISO.calculate restricted).toOption.map ISO.Effects.exerciseAddition = some 0 ∧
    (ISO.calculate election30).toOption.map ISO.Effects.exerciseAddition = some 300000 ∧
    (ISO.calculate {election30 with filed83b := some ⟨2025,4,14⟩}).toOption.map
      ISO.Effects.exerciseAddition = some 300000 ∧
    (ISO.calculate {election30 with filed83b := some ⟨2025,4,15⟩}).toOption.isNone :=
    by decide +kernel

theorem moving_between_dates :
    (result nonresidentExercise).bind (·.events.caOptionSource) = some ⟨0,0,210000⟩ ∧
    (result (moved false)).bind (·.events.caOptionSource) = some ⟨210000,0,0⟩ ∧
    (result (moved true)).bind (·.events.caOptionSource) = some ⟨300000,100000,0⟩ ∧
    (result {nonresidentExercise with optionSource := none}).isNone := by decide +kernel

theorem excess_tranche :
    (ISO.calculate {highISO with firstExercisableShares := 1001}).toOption.isNone ∧
    ISO.sharesWithinLimit 100 100 1000 = 999 := by decide +kernel

theorem issue_date_boundary :
    QSBS.tier 20250704 20300704 = .unavailable ∧
    QSBS.tier 20250705 20280705 = .half ∧
    QSBS.tier 20250705 20300705 = .full := by decide +kernel

theorem issuer_limit_and_nonconformity :
    QSBS.oldLimit false 9500000 60000 = 600000 ∧
    (result (founder 2006)).map (fun s =>
      (s.federal.audit.reg28,s.events.stock.amtPreference,s.california.worldAGI)) =
      some (500000,35000,1100000) ∧
    (result (founder 2016)).map (fun s => (s.federal.line.agi,s.california.worldAGI,s.netTax)) =
      some (100000,1100000,129680) := by decide +kernel

theorem loss_offsets_addback :
    (result lossOffset).map (fun s =>
      (s.events.stock.excluded,s.federal.line.agi,s.california.worldAGI)) =
        some (5000,97000,99500) := by decide +kernel

theorem publication550 :
    (Trade.calculate wash550).toOption.map (fun t => (t.federal.reportedCents,
      t.federal.replacements.map (·.matchingTaxableBasisCents))) =
      some (-25000,[some 325000,some 137500]) ∧
    (result differentBasis).map (fun s => (s.federal.line.agi,s.california.worldAGI)) =
      some (99750,99250) := by decide +kernel

theorem january_purchases :
    (Trade.calculate (washIRA 19)).toOption.map (·.federal.deniedCents) = some 100000 ∧
    (Trade.calculate (washIRA 20)).toOption.map (·.federal.deniedCents) = some 0 ∧
    (Trade.calculate {washIRA 19 with reviewedThrough := ⟨2025,12,31⟩, purchases := []}).toOption.isNone ∧
    (Trade.calculate {washIRA 19 with caFollowsIraTreatment := false}).toOption.isNone := by decide +kernel

theorem foreign_stack_and_nonconformity :
    (result feie).map (fun s =>
      (s.events.excludedWages,s.federal.line.agi,s.federal.line.regularTax,s.california.worldAGI)) =
    some (130000,40000,5820,170000) := by decide +kernel

theorem limited_debt :
    (result mortgage).map (fun s => (s.federal.line.deduction,s.california.deduction)) =
      some (30000,40000) := by decide +kernel

theorem early_disparity :
    (result simple).map (fun s => (s.federal.audit.earlyTax,s.california.otherTaxes)) =
      some (5000,1080) ∧
    (Early.assess {retirement with exception := .disabled72m7}).federalTax = 0 :=
    by decide +kernel

theorem deny_review :
    (result {isoHeld with base := {isoHeld.base with unresolved := ["residency"]}}).isNone ∧
    (result {baseline with foreignCredit := .election904j true true 301}).isNone ∧
    (result {baseline with parent := [{interestKid with estimatedPaymentsOrWithholding := true}]}).isNone :=
    by decide +kernel
end TaxLaw.Cases
