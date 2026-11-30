import TaxLaw.FicaWorkers

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

structure MixedPayPeriod where
  days : Nat
  timeTotal : Nat
  timeSocial : Nat
  timeMedical : Nat
  includesRailroad : Bool
  deriving Repr, ToJson, FromJson

def usablePeriod (m : MixedPayPeriod) : Bool :=
  0 < m.days && m.days ≤ 31 && 0 < m.timeTotal &&
    m.timeSocial ≤ m.timeMedical && m.timeMedical ≤ m.timeTotal && !m.includesRailroad

structure WageEvent3121 where
  pay : FicaPay
  worker : FicaWorker := {}
  period : Option MixedPayPeriod := none
  priorSocial : Nat := 0
  priorHI : Nat := 0
  acquiredAssetsOrBusinessUnit : Bool := false
  employedImmediatelyBeforeAndAfter : Bool := false
  predecessorSocial : Nat := 0
  predecessorHI : Nat := 0
  onlyForeignByTreaty : Bool := false
  paidByOtherRelatedCommonPaymaster : Bool := false
  tipsAccount : Option TipAccount := none
  formerEmployeeGroupTerm : Bool := false
  deriving Repr, ToJson, FromJson

def ordinaryPeriod (x : WageEvent3121) : Option MixedPayPeriod :=
  match x.worker.job with
  | .railroad => none
  | _ => x.period.filter usablePeriod

def taxableOccupation (x : WageEvent3121) (hi : Bool) : Bool :=
  let w := x.worker
  match ordinaryPeriod x with
  | some p => employee3121 w && 2*(if hi then p.timeMedical else p.timeSocial) ≥ p.timeTotal
  | none => specialEmployment w.job || (ordinaryFicaCoverage w x.pay.site &&
       (if hi then publicHI w.civil else publicSocial w.civil))

def homePieceworker (w : FicaWorker) := statutoryWork w.kind == some .homePiecework

def recognition3121 (x : WageEvent3121) : Nat :=
  if x.paidByOtherRelatedCommonPaymaster then 0 else
  match x.worker.job with
  | .uniformed _ _ _ amount | .peaceCorps amount => amount
  | .orderDuties (some p) => max 10000 p.perquisitesCentsForMonth
  | _ => remuneration3121 x.pay (homePieceworker x.worker)

def eventService (x : WageEvent3121) : TaxableService :=
  let prior (earlier other : Nat) := Payroll.prior
    ⟨x.acquiredAssetsOrBusinessUnit,x.employedImmediatelyBeforeAndAfter,other,earlier,0⟩
  let now := recognition3121 x
  ⟨prior x.priorSocial x.predecessorSocial,prior x.priorHI x.predecessorHI,
   if taxableOccupation x false then now else 0,if taxableOccupation x true then now else 0,
   x.onlyForeignByTreaty⟩

def affiliatePrincipal (s : TaxableService) (a : Affiliate3121) :=
  2*regularForService s + a.additionalMedicalTax3101b2Cents + a.additionsCents

structure TaxOnEvent where
  socialBaseCents : Nat
  hiBaseCents : Nat
  employeeRegularCents : Nat
  additionalWithholdingCents : Nat
  collectedUnder3102 : Nat
  employerRegularCents : Nat
  organizationPaysBoth : Bool
  deriving Repr, DecidableEq, ToJson

def priceFicaEvent (x : WageEvent3121) : Option TaxOnEvent := do
  let s := eventService x
  let employeeTax := regularForService s
  let subject := medicalForService s > 0
  let both := subject && (coveredAffiliate x.worker.location ||
    (match x.worker.job with | .orderDuties .. => true | _ => false))
  let mode ← match x.worker.job, x.pay.source with
    | .international .., _ => some SpecialPayroll.transferredInternational
    | _, .tips _ =>
      if subject then x.tipsAccount.map SpecialPayroll.reportedTips else some .ordinary
    | _, .deathBenefit true =>
      some (if x.formerEmployeeGroupTerm then .formerEmployeeGroupTerm else .ordinary)
    | _, _ => some .ordinary
  let collect ← requiredCollection ⟨s,mode,0,0,true⟩
  return ⟨socialForService s,medicalForService s,employeeTax,additionalForService s,
    if both then 0 else collect,employeeTax,both⟩

def beforeAndAfterEmployer : WageEvent3121 :=
  {pay := {cents := 3000000}, acquiredAssetsOrBusinessUnit := true,
   employedImmediatelyBeforeAndAfter := true, predecessorSocial := 17500000,
   predecessorHI := 17500000}

theorem successor_uses_both_prior_bases :
    priceFicaEvent beforeAndAfterEmployer = some ⟨110000,3000000,50320,4500,54820,50320,false⟩ :=
  by decide +kernel

theorem event_has_one_social_ceiling (x : WageEvent3121) :
    socialForService (eventService x) ≤ 17610000 := by
  unfold socialForService
  split <;> omega

theorem half_time_applies_through_day31 :
    taxableOccupation {pay := {cents := 90000}, period := some ⟨31,100,50,50,false⟩} false = true ∧
    taxableOccupation {pay := {cents := 90000}, period := some ⟨31,100,49,49,false⟩} false = false ∧
    taxableOccupation {pay := {cents := 90000}, period := some ⟨32,100,49,49,false⟩} false = true :=
  by decide +kernel

def employmentRows3121 (x : WageEvent3121) : TradeRows :=
  let w := x.worker
  let fam := w.family
  let l := w.location
  let loc := x.pay.site
  let c := excludedOccupation w.job fam.ageNow
  let reason (i : Nat) := clause (c.1.contains i) (!c.2) (TradeEffect.applies "Excepted occupation")
  let statutory (r : StatutoryWork) := traceIf (statutoryWork w.kind == some r) "Statutory employee"
  let agr (r : WorkSite) := traceIf (loc == r) "Agricultural labor"
  let agrSingle := match loc with | .handling _ none _ => true | _ => false
  let agrGroup := match loc with | .handling _ (some _) _ => true | _ => false
  let employer := l.employer
  let partner := match employer with | .partnership .. => true | _ => false
  let wages := recognition3121 x
  let military := match w.job with | .uniformed .. => specialEmployment w.job | _ => false
  let peace := match w.job with | .peaceCorps _ => true | _ => false
  let order := match w.job with | .orderDuties _ => specialEmployment w.job | _ => false

  [[traceIf (taxableOccupation x false) "OASDI employment"],
   [reason 53],
   [reason 54],
   [traceIf (fam.relationship == .child && fam.ageNow < 18) "Child employed by parent"],
   [traceIf (relatedNonBusiness fam loc) "Excluded family service"]] ++
  List.replicate 3 [traceIf (loc == .privateHome && fam.relationship == .parent && parentCare fam) "Caregiving exception"] ++
  [[traceIf (foreignVoyageException l) "Excepted foreign voyage"]] ++
  civilCoverageRows w.civil ++

  [[reason 110],
   [reason 111],
   [reason 112],
   [reason 113],
   [reason 114],
   [reason 115],
   [reason 116],
   [reason 117],
   [reason 118],
   [reason 119],
   [reason 120],
   [reason 121],
   [reason 122],
   [reason 123],
   [reason 124],
   [reason 125],
   [reason 126],
   [reason 127],
   [reason 128],
   [traceIf true "Repealed"],
   [reason 130],
   [reason 131],
   [reason 132],
   [reason 133],
   [reason 134],
   [reason 135],
   [reason 136],
   [reason 137],
   [reason 138],
   [reason 139]] ++
  List.replicate 3 [traceIf (minorHome fam loc) "Under-age nonprincipal household work"] ++
  [[reason 143],
   [reason 144],
   [ratioIf (ordinaryPeriod x).isSome (medicalForService (eventService x)) 100],
   [traceIf (employee3121 w) "Employee"],
   [traceIf (w.kind == EmployeeKind3121.officer) "Officer"],
   [traceIf (w.kind == EmployeeKind3121.commonLaw) "Common law"],
   [traceIf (statutoryWork w.kind).isSome "Continuing personal services without substantial investment"],
   [statutory .qualifyingDriver],
   [statutory .fullTimeLifeSales],
   [statutory .homePiecework],
   [statutory .qualifyingSales],
   [traceIf (statutoryWork w.kind).isSome "Continuing personal services without substantial investment"],
   [traceIf (covered218 w) "Covered agreement"]] ++
  List.replicate 3 [traceIf l.withinStatesOrTerritories "Territorial service included"] ++
  [[traceIf (l.worker == .puertoRico) "Puerto Rican citizen included"],
   [traceIf (americanVoyage l) "American ship or aircraft"],
   [traceIf (farmService loc) "Agricultural labor"],
   [agr .cultivation],
   [agr .operatorMajorityOnFarm],
   [agr .commodityGinningWater],
   [traceIf (agrSingle && farmService loc) "Single operator produces majority"],
   [traceIf (agrGroup && farmService loc) "Qualifying group produces all"],
   [traceIf (match loc with | .handling _ _ b => b | _ => false) "Commercial or terminal-market exception"],
   [agr .farmNonbusiness],
   [traceIf (farmService loc) "Agricultural labor"],
   [traceIf (deemedAmerican l) "American employer"],
   [traceIf (employer == .government) "United States"],
   [traceIf (employer == .resident) "US resident"],
   [traceIf (partner && americanEmployer employer) "Two thirds resident partners"],
   [traceIf (employer == .trust true) "All trustees resident"],
   [traceIf (employer == .domesticCorporation) "Domestic corporation"],
   [valueIf (loc == .privateHome && x.pay.inCash && x.pay.privateHomeRoundedPerReg) (Payroll.dollars x.pay.cents)],
   [ratioIf military wages 100],
   [ratioIf peace wages 100],
   [ratioIf order wages 100],
   [ratioIf (x.pay.source == .servingJudge371) x.pay.cents 100]]

end TaxLaw.BusinessCreditsLaw
