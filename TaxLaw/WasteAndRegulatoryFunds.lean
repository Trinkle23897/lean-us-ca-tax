import TaxLaw.MarketEntries
import TaxLaw.AnnualGeneration
import TaxLaw.LaterOperators
import TaxLaw.RegulatoryFunds
import TaxLaw.QuarterReceipts
import TaxLaw.ElectionContinuityForS

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive FeeSuccession where
  | battery | lumber | electronicWaste | tire | vapor | regulatedRetail | localPrepay | otherPart30 | none
  deriving Repr, DecidableEq, ToJson, FromJson

structure CaliforniaLevyPeriod where
  siteIndex : Nat := 0
  exemptedMilliTons : Nat := 0
  fiscalStart : Nat := 0
  facilityDollars : Nat := 0
  leadCents : Nat := 0
  oldSection : Nat := 0
  wasteTons : Nat := 0
  detentionAccountRevenue : Nat := 0
  refundsCosts : Nat := 0
  liabilityCents : Nat := 0
  resultingTaxInterestPenalty : Nat := 0
  units : Nat := 0
  nonhazardousDecision : Bool := false
  afterJuneReporting : Bool := false
  facilityFee : Bool := false
  newAssessmentJ : Bool := false
  consolidatedFiles : Bool := false
  annualAuthenticated : Bool := false
  priorInterim : Bool := false
  facilityChanged : Bool := false
  occupationalLead : Bool := false
  annual252056 : Bool := false
  cfr172 : Bool := false
  health25501 : Bool := false
  vehicle24027 : Bool := false
  ccr11603 : Bool := false
  fee77145 : Bool := false
  motor : Bool := false
  railroad : Bool := false
  wasteParticipant : Bool := false
  levySubject48000 : Bool := false
  dataProvided : Bool := false
  publishTotals : Bool := false
  legislatureAppropriates : Bool := false
  enacted2465 : Bool := false
  immigrationServices : Bool := false
  samePeriod6071or6814 : Bool := false
  coveredUse : Bool := false
  localPurchasesInstallsUses : Bool := false
  assessmentEvasion : Bool := false
  commercialGainAndKnowledge : Bool := false
  commercialOffenseInState : Bool := false
  saleInstallationTransferPossession : Bool := false
  defenseCorporation : Bool := false
  confirmedDevice : Bool := false
  confirmedRegister : Bool := false
  confirmedProgram : Bool := false
  transactionData : Bool := false
  completedApplication : Option California.Date := none
  generated : Option California.Date := none
  handled : Option California.Date := none
  assessed : Option California.Date := none
  permitGranted : Option California.Date := none
  oldEvent : Option California.Date := none
  oldDue : Option California.Date := none
  period : Option California.Date := none
  surfaceRule : Option Bool := none
  feeKind : FeeSuccession := .none
  waste : Option Environmental.Waste := none
  detention : Option Environmental.Operator := none
  deriving Repr, FromJson, ToJson

structure CaliforniaLevyFiling where
  determinationFrom : Option California.Date
  excludeGenerated : Bool
  generator : Option Environmental.Fees
  combinedReturn : Bool
  facilityInstallments : Option (California.Date × California.Date)
  assessmentDue : Option California.Date
  notifyBy : Option California.Date
  annualDue : Option California.Date
  collectionContinues : Bool
  material : Bool
  surface : Bool
  surfaceDue : Option California.Date
  solidDue : Option California.Date
  solidCents : Option (Nat × Nat)
  operator : Option Environmental.Annual
  dueProcessFund : Option Nat
  section7300Fund : Bool
  successorCents : Nat
  misdemeanor : Bool
  commercialOffense : Bool
  maximumFine : Option Nat
  resultingLiabilityCents : Nat
  deriving Repr, DecidableEq, ToJson

def environmentalFiling (x : CaliforniaLevyPeriod) : CaliforniaLevyFiling :=
  let cutoff := (x.completedApplication.filter fun d =>
    d.valid && x.nonhazardousDecision && x.afterJuneReporting).map fun d => {d with day := 1}
  let excluded := cutoff.any fun c => [x.generated,x.handled].all
    (fun t => t.any (fun d => d.valid && d.stamp ≥ c.stamp))
  let annual := x.waste.bind fun w =>
    if !excluded || x.exemptedMilliTons == 0 then (Environmental.compute w).toOption else do
      let t ← w.fullyChargeableBySiteMilliTons[x.siteIndex]?
      if t < x.exemptedMilliTons || !x.generated.any (fun d => d.year == w.calendar) then none else
        (Environmental.compute {w with
          fullyChargeableBySiteMilliTons := w.fullyChargeableBySiteMilliTons.set x.siteIndex (t-x.exemptedMilliTons)}).toOption
  let year := x.fiscalStart
  let single := x.facilityFee && year == 2022 && x.newAssessmentJ
  let split := x.facilityFee && year ≥ 2022 && !single
  let material := x.cfr172 || x.health25501 || x.vehicle24027 || x.ccr11603
  let surface := material && x.surfaceRule.getD x.fee77145
  let liable := x.samePeriod6071or6814 && x.feeKind != .localPrepay && x.feeKind != .none &&
    x.period.any (fun d => d.valid && d.year ≥ 2024)
  let rule := x.confirmedDevice || x.confirmedProgram
  let commercial := rule && x.commercialGainAndKnowledge && x.commercialOffenseInState && !x.defenseCorporation
  let detained := x.detention.bind fun d => (Environmental.operator d).toOption
  let eligible := detained.any (·.applies)
  { determinationFrom := cutoff
    excludeGenerated := excluded
    generator := annual
    combinedReturn := x.facilityFee || annual.isSome || x.annual252056
    facilityInstallments := if split then some (ExciseAssessment.splitYear year) else none
    assessmentDue := (x.assessed.filter fun d => d.valid && single).map (California.Statute.plusDays 30)
    notifyBy := (x.permitGranted.filter fun d => d.valid && !x.priorInterim).map (California.Statute.plusDays 30)
    annualDue := (x.period.filter fun d => d.valid && (x.occupationalLead || x.annual252056)).map (fun d => Procedure.monthEndAfter ⟨d.year,12,31⟩ 2)
    collectionContinues := x.oldEvent.any fun d => d.valid && x.oldDue.any (fun t => t.valid && Environmental.grandfather d t x.oldSection)
    material := material
    surface := surface
    surfaceDue := if !surface || x.motor == x.railroad then none
       else if x.motor then some ⟨year,12,31⟩ else (x.assessed.filter (·.valid)).map (Environmental.surfaceFeeDue false year)
    solidDue := (x.period.filter fun d => d.valid && x.levySubject48000).map (fun d => Procedure.months {HistoricalLevies.quarterLast d with day := 25} 1)
    solidCents := (x.period.filter fun d => d.valid2025 && x.levySubject48000).map (fun _ => Environmental.solid x.wasteParticipant x.wasteTons)
    operator := detained
    dueProcessFund := if eligible then some (x.detentionAccountRevenue-x.refundsCosts) else none
    section7300Fund := eligible && x.enacted2465
    successorCents := if liable then x.liabilityCents else 0
    misdemeanor := rule && x.localPurchasesInstallsUses && x.assessmentEvasion
    commercialOffense := commercial
    maximumFine := Environmental.gainSanction commercial (x.saleInstallationTransferPossession && x.units > 0) x.defenseCorporation x.units
    resultingLiabilityCents := if rule && x.coveredUse then x.resultingTaxInterestPenalty else 0 }

def applyEnvironmentalFiling (x : CaliforniaLevyPeriod) := some (environmentalFiling x)
def wasteFeePeriod (y : Nat) : CaliforniaLevyPeriod :=
  {fiscalStart := y, facilityFee := true, facilityDollars := 4400,
   period := some ⟨y,7,1⟩, detention := some (Environmental.beginning y 7 1),
   waste := if y == 2025 then some (Environmental.site 5000 30001) else none,
   nonhazardousDecision := true, afterJuneReporting := true,
   completedApplication := some ⟨y,7,31⟩, generated := some ⟨y,7,1⟩,
   handled := some ⟨y,7,1⟩, exemptedMilliTons := 1}

theorem environmental_periods :
    (environmentalFiling (wasteFeePeriod 2025)).generator.map (·.handlingCents) = some 0 ∧
    (environmentalFiling (wasteFeePeriod 2023)).facilityInstallments.map Prod.snd = some ⟨2024,2,28⟩ ∧
    (environmentalFiling (wasteFeePeriod 2025)).operator.map (·.quarterCents) = some 0 ∧
    (environmentalFiling (wasteFeePeriod 2028)).operator.bind (·.fileBy) = some ⟨2029,7,31⟩ := by decide +kernel

def wasteAccounts43152Rows (x : CaliforniaLevyPeriod) : TradeRows :=
  let v := environmentalFiling x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.combinedReturn],
   [ok (v.combinedReturn && x.consolidatedFiles)]]

def wasteAccounts43804Rows (x : CaliforniaLevyPeriod) : TradeRows :=
  let v := environmentalFiling x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.material],
   [ok x.cfr172],
   [ok x.health25501],
   [ok x.vehicle24027],
   [ok x.ccr11603]]

def wasteAccounts43806Rows (x : CaliforniaLevyPeriod) : TradeRows :=
  let v := environmentalFiling x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.surface],
   [ok x.surfaceRule.isSome]]

def wasteAccounts43807Rows (x : CaliforniaLevyPeriod) : TradeRows :=
  let v := environmentalFiling x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let due (b : Bool) := day (v.surfaceDue.filter fun _ => b)

  [[ok v.surface],
   [due x.motor],
   [due x.railroad]]

def wasteAccounts45151Rows (x : CaliforniaLevyPeriod) : TradeRows :=
  let v := environmentalFiling x
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[day v.solidDue],
   [centProjection v.solidCents (fun z => z.1 + z.2)]]

def wasteAccounts45901Rows (x : CaliforniaLevyPeriod) : TradeRows :=
  let v := environmentalFiling x

  [[centProjection v.solidCents (fun z => z.1 + z.2)],
   [centProjection v.solidCents (fun z => z.1)],
   [centProjection v.solidCents (fun z => z.2)]]

def wasteAccounts45981Rows (x : CaliforniaLevyPeriod) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok x.dataProvided],
   [ok x.publishTotals]]

def wasteAccounts53001Rows (x : CaliforniaLevyPeriod) : TradeRows :=
  let v := environmentalFiling x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)

  [[ok v.operator.isSome],
   [traceIf x.detention.isSome "California Department of Tax and Fee Administration"],
   [num (v.operator.map (fun z => z.fiscalYearBeginning))],
   [centProjection x.detention (fun z => z.caAttributedGrossCents)],
   [ok (x.detention.any (fun z => z.is7320Operator))]]

def wasteAccounts53002Rows (x : CaliforniaLevyPeriod) : TradeRows :=
  let v := environmentalFiling x
  let ok (b : Bool) := traceIf b "Applicable"
  let applied := v.operator.any (·.applies)

  [[fractionProjection v.operator (fun z => (z.quarterCents,400))],
   [ok applied]]

def wasteAccounts53004Rows (x : CaliforniaLevyPeriod) : TradeRows :=
  let v := environmentalFiling x
  let applied := v.operator.any (·.applies)

  [[traceIf applied "Collection, reporting, refunds and appeals"],
   [traceIf applied "Emergency rule under Chapter 3.5"]]

def wasteAccounts53005Rows (x : CaliforniaLevyPeriod) : TradeRows :=
  let v := environmentalFiling x
  let ok (b : Bool) := traceIf b "Applicable"
  let applied := v.operator.any (·.applies)

  [[cashProjection (v.dueProcessFund.filter fun _ => !v.section7300Fund) Int.ofNat],
   [ok v.section7300Fund],
   [ok (applied && x.legislatureAppropriates && x.immigrationServices)]]

def wasteAccounts53006Rows (x : CaliforniaLevyPeriod) : TradeRows :=
  let v := environmentalFiling x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let applied := v.operator.any (·.applies)

  [[day (v.operator.bind (·.fileBy))],
   [ok (applied && x.annualAuthenticated)]]

def wasteAccounts55191Rows (x : CaliforniaLevyPeriod) : TradeRows :=
  let v := environmentalFiling x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let receivable (k : FeeSuccession) := pay (x.feeKind == k) v.successorCents

  [[pay x.samePeriod6071or6814 v.successorCents],
   [receivable .otherPart30],
   [receivable .battery],
   [receivable .lumber],
   [receivable .electronicWaste],
   [receivable .tire],
   [receivable .vapor],
   [receivable .regulatedRetail],
   [ok (x.feeKind == .localPrepay)],
   [ok x.samePeriod6071or6814]]

def wasteAccounts43002_3Rows (x : CaliforniaLevyPeriod) : TradeRows :=
  let v := environmentalFiling x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[day v.determinationFrom, ok v.excludeGenerated],
   [ok x.afterJuneReporting]]

def wasteAccounts43152_13Rows (x : CaliforniaLevyPeriod) : TradeRows :=
  let v := environmentalFiling x
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[day (v.annualDue.filter fun _ => x.occupationalLead)],
   [pay (x.annualAuthenticated && x.occupationalLead) x.leadCents]]

def wasteAccounts43152_6Rows (x : CaliforniaLevyPeriod) : TradeRows :=
  let v := environmentalFiling x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[day (v.facilityInstallments.map Prod.fst), ratioIf v.facilityInstallments.isSome x.facilityDollars 2],
   [day ((v.facilityInstallments.filter fun _ => x.fiscalStart == 2023).map Prod.snd)],
   [day v.assessmentDue],
   [day (v.facilityInstallments.map Prod.snd), ok x.annualAuthenticated],
   [val x.facilityFee x.facilityDollars],
   [ok (x.fiscalStart ≥ 2022)]]

def wasteAccounts43152_8Rows (x : CaliforniaLevyPeriod) : TradeRows :=
  let v := environmentalFiling x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[ok (v.notifyBy.isSome || x.facilityChanged)],
   [day v.notifyBy],
   [ok x.facilityChanged]]

def wasteAccounts43152_9Rows (x : CaliforniaLevyPeriod) : TradeRows :=
  let v := environmentalFiling x
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[day ((v.generator.map (·.environmentalReturnNominal)).orElse fun _ => v.annualDue.filter fun _ => x.annual252056)],
   [cashProjection v.generator (fun z => z.environmentalDollars)]]

def wasteAccounts43507_5Rows (x : CaliforniaLevyPeriod) : TradeRows :=
  let v := environmentalFiling x
  let ok (b : Bool) := traceIf b "Applicable"
  let old (n : Nat) := ok (v.collectionContinues && x.oldSection == n)

  [[ok v.collectionContinues],
   [old 1],
   [old 2],
   [old 3],
   [traceIf v.collectionContinues "Original collection law including interest and penalties"]]

def wasteAccounts55363_5Rows (x : CaliforniaLevyPeriod) : TradeRows :=
  let v := environmentalFiling x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[ok v.misdemeanor],
   [ok v.commercialOffense, pay x.coveredUse v.resultingLiabilityCents],
   [cashProjection (v.maximumFine.filter fun _ => x.units ≤ 3) Int.ofNat],
   [cashProjection (v.maximumFine.filter fun _ => x.units > 3) Int.ofNat],
   [ok x.defenseCorporation],
   [ok (x.confirmedDevice || x.confirmedProgram)],
   [ok x.confirmedDevice],
   [ok x.confirmedRegister],
   [ok x.confirmedProgram],
   [ok x.transactionData],
   [traceIf (v.misdemeanor || v.commercialOffense) "Other prosecution remains available"]]

def wasteReturnsCalcRule (k : String) (x : CaliforniaLevyPeriod) : Option (Resolution CaliforniaLevyFiling) := do
  guard (["CA:43152@RTC43152.20247249","CA:43804@RTC43804.199412239","CA:43806@RTC43806.199412239","CA:43807@RTC43807.199412239","CA:45151@RTC45151.200245928","CA:45901@RTC45901.20093185","CA:45981@RTC45981.201065426","CA:53001@RTC53001.20267401","CA:53002@RTC53002.20267401","CA:53004@RTC53004.20267401","CA:53005@RTC53005.20267401","CA:53006@RTC53006.20267401","CA:55191@RTC55191.202351135","CA:43002.3@RTC43002.3.20217383","CA:43152.13@RTC43152.13.200245925","CA:43152.6@RTC43152.6.20247250","CA:43152.8@RTC43152.8.20217398","CA:43152.9@RTC43152.9.20217399","CA:43507.5@RTC43507.5.20266216","CA:55363.5@RTC55363.5.20135322"].contains k)
  let r ← applyEnvironmentalFiling x
  return .onlyWhen true r r

theorem wasteReturnsCalc_exact (k : String) (x : CaliforniaLevyPeriod) (r : CaliforniaLevyFiling) :
    resolve (wasteReturnsCalcRule k) x = some r ↔ permits (wasteReturnsCalcRule k) x r :=
  prescribed_effect _ _ _

inductive WasteReturnsQuestion where
  | wasteAccounts43152 (facts : CaliforniaLevyPeriod)
  | wasteAccounts43804 (facts : CaliforniaLevyPeriod)
  | wasteAccounts43806 (facts : CaliforniaLevyPeriod)
  | wasteAccounts43807 (facts : CaliforniaLevyPeriod)
  | wasteAccounts45151 (facts : CaliforniaLevyPeriod)
  | wasteAccounts45901 (facts : CaliforniaLevyPeriod)
  | wasteAccounts45981 (facts : CaliforniaLevyPeriod)
  | wasteAccounts53001 (facts : CaliforniaLevyPeriod)
  | wasteAccounts53002 (facts : CaliforniaLevyPeriod)
  | wasteAccounts53004 (facts : CaliforniaLevyPeriod)
  | wasteAccounts53005 (facts : CaliforniaLevyPeriod)
  | wasteAccounts53006 (facts : CaliforniaLevyPeriod)
  | wasteAccounts55191 (facts : CaliforniaLevyPeriod)
  | wasteAccounts43002_3 (facts : CaliforniaLevyPeriod)
  | wasteAccounts43152_13 (facts : CaliforniaLevyPeriod)
  | wasteAccounts43152_6 (facts : CaliforniaLevyPeriod)
  | wasteAccounts43152_8 (facts : CaliforniaLevyPeriod)
  | wasteAccounts43152_9 (facts : CaliforniaLevyPeriod)
  | wasteAccounts43507_5 (facts : CaliforniaLevyPeriod)
  | wasteAccounts55363_5 (facts : CaliforniaLevyPeriod)
  deriving Repr, ToJson, FromJson

def wasteReturnsPlan : WasteReturnsQuestion → Plan TradeEffect
  | .wasteAccounts43152 x => ⟨"CA:43152@RTC43152.20247249",wasteAccounts43152Rows x⟩
  | .wasteAccounts43804 x => ⟨"CA:43804@RTC43804.199412239",wasteAccounts43804Rows x⟩
  | .wasteAccounts43806 x => ⟨"CA:43806@RTC43806.199412239",wasteAccounts43806Rows x⟩
  | .wasteAccounts43807 x => ⟨"CA:43807@RTC43807.199412239",wasteAccounts43807Rows x⟩
  | .wasteAccounts45151 x => ⟨"CA:45151@RTC45151.200245928",wasteAccounts45151Rows x⟩
  | .wasteAccounts45901 x => ⟨"CA:45901@RTC45901.20093185",wasteAccounts45901Rows x⟩
  | .wasteAccounts45981 x => ⟨"CA:45981@RTC45981.201065426",wasteAccounts45981Rows x⟩
  | .wasteAccounts53001 x => ⟨"CA:53001@RTC53001.20267401",wasteAccounts53001Rows x⟩
  | .wasteAccounts53002 x => ⟨"CA:53002@RTC53002.20267401",wasteAccounts53002Rows x⟩
  | .wasteAccounts53004 x => ⟨"CA:53004@RTC53004.20267401",wasteAccounts53004Rows x⟩
  | .wasteAccounts53005 x => ⟨"CA:53005@RTC53005.20267401",wasteAccounts53005Rows x⟩
  | .wasteAccounts53006 x => ⟨"CA:53006@RTC53006.20267401",wasteAccounts53006Rows x⟩
  | .wasteAccounts55191 x => ⟨"CA:55191@RTC55191.202351135",wasteAccounts55191Rows x⟩
  | .wasteAccounts43002_3 x => ⟨"CA:43002.3@RTC43002.3.20217383",wasteAccounts43002_3Rows x⟩
  | .wasteAccounts43152_13 x => ⟨"CA:43152.13@RTC43152.13.200245925",wasteAccounts43152_13Rows x⟩
  | .wasteAccounts43152_6 x => ⟨"CA:43152.6@RTC43152.6.20247250",wasteAccounts43152_6Rows x⟩
  | .wasteAccounts43152_8 x => ⟨"CA:43152.8@RTC43152.8.20217398",wasteAccounts43152_8Rows x⟩
  | .wasteAccounts43152_9 x => ⟨"CA:43152.9@RTC43152.9.20217399",wasteAccounts43152_9Rows x⟩
  | .wasteAccounts43507_5 x => ⟨"CA:43507.5@RTC43507.5.20266216",wasteAccounts43507_5Rows x⟩
  | .wasteAccounts55363_5 x => ⟨"CA:55363.5@RTC55363.5.20135322",wasteAccounts55363_5Rows x⟩

abbrev wasteReturnsRule := readPlan wasteReturnsPlan
theorem wasteReturns_cases (k : String) (x : WasteReturnsQuestion) (v : Judgments TradeEffect) :
    resolve (wasteReturnsRule k) x = some v ↔ permits (wasteReturnsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
