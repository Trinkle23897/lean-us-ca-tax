import TaxLaw.CompanyPayments
import TaxLaw.LossCompany
import California.Administration
import TaxLaw.ParcelFlow
import TaxLaw.SupplementRoll

/-! 2025 Form 1120, Form 100, Schedule P (100) and BOE-100-B.
    Income tax amounts are whole dollars unless stated otherwise.
    Federal carryovers are available after all other limitations.
    No farming or insurance losses, §199A or §250 adjustments. -/
namespace TaxLaw.CorporationAmounts
open California.Enterprise

/-- The unused part of line 28 must cover both the shortfall of available
    post-2017 losses and the rounded 20% of income left after older losses. -/
def federalBase (income old recent : Nat) :=
  let rest := income - old
  max (rest - recent) ((rest + 2) / 5)

theorem line29a (income old recent : Nat) :
    let used := Corp.applyNOL income old recent
    used.old + used.recent = income - federalBase income old recent ∧
    used.taxable = federalBase income old recent := by
  simp only [Corp.applyNOL, Corp.eighty, federalBase]
  omega

theorem regular1120 (p : Int) (u : Corp.Federal) :
    let t := federalBase p.toNat (Corp.lossBucket u.losses false) (Corp.lossBucket u.losses true)
    (Corp.federal p u).regular = (21*t + 50)/100 := by
  simp only [Corp.federal, (line29a _ _ _).2, California.Equity.federal1120,
    California.percent, California.nearest]
  omega

/-- General inverse of Schedule J line 1a. This includes zero tax and the
    $499 test for a §6655 base consisting solely of that regular tax. -/
theorem regular1120_at_most (p : Int) (u : Corp.Federal) (limit : Nat) :
    let maxIncome := (100*limit + 49)/21
    (Corp.federal p u).regular ≤ limit ↔
      p.toNat ≤ Corp.lossBucket u.losses false +
        min (Corp.lossBucket u.losses true + maxIncome) (5*maxIncome + 2) := by
  rw [regular1120]
  simp only [federalBase]
  omega

/-- Form 100 line 22, restricted to the positive tax base. Line 21 losses
    remain available even when ordinary losses are suspended. -/
def stateBase (income tested : Int) (ordinary disaster : Nat) : Int :=
  let room := (income - disaster).toNat
  if tested ≥ 1000000 then room else (room - ordinary : Nat)

theorem line22 (x : Corporation) :
    (corporate x).taxable =
      stateBase x.incomeBeforeNOL x.suspensionIncome x.eligibleNOL x.eligibleDisaster := by
  simp only [corporate, allowedNOL, California.pos, stateBase]
  split <;> split <;> omega

/-- Schedule P lines 6–8. Removing a rounded 90% leaves 10% with
    half-dollar ties down. Line 7a disaster losses are outside that limit. -/
def alternativeBase (line6 tested : Int) (ordinary disaster : Nat) :=
  if tested ≥ 1000000 ∨ line6 ≤ 0 then line6 - (disaster : Int)
  else max (line6 - (ordinary : Int)) ((line6 + 4)/10) - disaster

theorem scheduleP8 (a : CorpAMT) (tested : Int) :
    let line6 := a.beforeACE + aceAdjustment a.beforeACE a.ace a.priorNetIncrease
    companyAMTI a tested = alternativeBase line6 tested a.eligibleNOL a.eligibleDisaster := by
  simp only [companyAMTI, allowedNOL, California.pos, California.percent,
    California.nearest, alternativeBase]
  split <;> split <;> omega

/-- Schedule P lines 9–15. Phase out the exemption in whole dollars. -/
def tentative (amti : Int) : Int :=
  let excess := (amti - 150000).toNat
  let exempt := 40000 - (excess + 2)/4
  (133 * (amti - (exempt : Int)).toNat + 1000) / 2000

theorem scheduleP15 (taxable amti : Int) :
    companyTMT false taxable amti = tentative amti := by
  simp only [companyTMT, tentative, Bool.false_eq_true, ↓reduceIte, California.pos,
    California.portion, California.percent, California.nearest]
  omega

/-- The no-credit Form 100 total is the largest of three independently
    calculated amounts. A first-year company may still owe AMT. -/
theorem line30 (x : Corporation) (c : x.financial = false)
    (credits : x.businessAboveTMT + x.businessBelowTMT + x.priorAMT +
       x.uncappedBelowTMT + x.eligibleAMTCredit = 0) :
    let r := corporate x
    r.tax = max (minimum x.status) (max ((221*r.taxable + 1250)/2500) (tentative r.amti)) := by
  obtain ⟨ha,hb,hc,hd,he⟩ : x.businessAboveTMT = 0 ∧ x.businessBelowTMT = 0 ∧
    x.priorAMT = 0 ∧ x.uncappedBelowTMT = 0 ∧ x.eligibleAMTCredit = 0 := by omega
  have h := scheduleP15 (corporate x).taxable (corporate x).amti
  simp only [corporate, cRate, c, ha, hb, hc, hd, he, Bool.false_eq_true, ↓reduceIte,
    California.portion, California.nearest, California.pos] at *
  omega

/-- A continuing C corporation, all income assigned to California. A 2017
    and a 2018 federal carryover straddle the federal change. State regular
    and AMT carryovers are separately established. -/
def firm (income : Nat) (deduction : Corp.StateDeduction) : Corp.Corporation2025 :=
  { Cases.company with
    operatingProfit := income
    stateDeduction := deduction
    us := {Cases.regularUS with losses := [⟨2017,100000⟩,⟨2018,1000000⟩]}
    state := {Cases.company.state with
      activities := {Cases.regularCA with sales := ⟨2800000,2800000⟩}
      ordinaryNOL := 1000000
      eligibleAMTNOL := 1000000} }

theorem firm_accepted (n : Nat) (d : Corp.StateDeduction) :
    Corp.calculate (firm n d) = .ok (Corp.combine (firm n d) n true) := by
  have v : Corp.validate (firm n d).us = .ok () := by rfl
  have active : Corp.nexus (firm n d).state.activities = some true := by rfl
  have week : Corp.shortYear (firm n d).state.activities = false := by rfl
  simp only [Corp.calculate, v, active, week]
  simp [firm, Cases.company, Cases.regularCA, Cases.regularUS]
  rfl

/-- A $1 million ordinary loss carries over on both the regular and AMT
    schedules. The suspension is tested before either carryover. -/
theorem firm_california (n : Nat) (d : Corp.StateDeduction) :
    let l := (Corp.combine (firm n d) n true).california
    let regularBase : Int := if n < 1000000 then 0 else n
    let amti := if n < 1000000 then ((n : Int)+4)/10 else n
    l.taxable = regularBase ∧ l.amti = amti ∧
      l.tax = max 800 (max ((221*regularBase + 1250)/2500) (tentative amti)) := by
  let x := Corp.parameters (firm n d).state .franchise n
  have ti : (corporate x).taxable = if n < 1000000 then 0 else (n : Int) := by
    rw [line22]
    simp only [x, Corp.parameters, firm, Cases.company, stateBase]
    split <;> split <;> omega
  have alt : (corporate x).amti = if n < 1000000 then ((n : Int)+4)/10 else n := by
    change companyAMTI _ _ = _
    rw [scheduleP8]
    simp [x, Corp.parameters, firm, Cases.company, aceAdjustment,
      California.percent, California.nearest, alternativeBase]
    split <;> split <;> omega
  refine ⟨ti,alt,?_⟩
  change (corporate x).tax = _
  rw [line30 x rfl rfl, ti, alt]
  rfl

/-- Below the suspension, AMT can raise the tax above $800 even when
    ordinary losses offset the entire regular tax base. -/
theorem minimum_after_losses (n : Nat) (d : Corp.StateDeduction) (below : n < 1000000) :
    (Corp.combine (firm n d) n true).california.tax = 800 ↔ n ≤ 520375 := by
  have amounts := (firm_california n d).2.2
  simp only [below, ↓reduceIte] at amounts
  rw [amounts]
  simp only [tentative]
  omega

theorem after_suspension (n : Nat) (d : Corp.StateDeduction) (high : 1000000 ≤ n) :
    (Corp.combine (firm n d) n true).california.tax = (221*(n:Int) + 1250)/2500 := by
  have amounts := (firm_california n d).2.2
  simp only [show ¬n < 1000000 by omega, ↓reduceIte] at amounts
  rw [amounts]
  simp only [tentative]
  omega

/-- The separately verified state deduction reduces the federal base
    before the §172 limit. Other federal taxes and credits are excluded. -/
theorem federal_after_state (n : Nat) (d : Corp.StateDeduction) :
    let r := Corp.combine (firm n d) n true
    let income := n - Corp.deduct d r.california.tax
    r.federal.netTax = (21*federalBase income 100000 1000000 + 50)/100 := by
  let u := (firm n d).us
  let p := (n:Int) - Corp.deduct d (Corp.combine (firm n d) n true).california.tax
  change (Corp.federal p u).netTax = _
  have free : (Corp.federal p u).netTax = (Corp.federal p u).regular := by
    have a : Corp.applicable u.group = false := by
      change Corp.applicable Cases.regularUS.group = false
      decide +kernel
    have b : Corp.largeReceipts u.group = false := by
      change Corp.largeReceipts Cases.regularUS.group = false
      decide +kernel
    have c : u.regularFTC = 0 := by rfl
    have e : u.retained = none := by rfl
    simp [Corp.federal, a, b, c, e, Corp.additional, Corp.tentative, Corp.beat, Corp.beatSubject]
  have pre : Corp.lossBucket u.losses false = 100000 := by rfl
  have post : Corp.lossBucket u.losses true = 1000000 := by rfl
  rw [free, regular1120, pre, post]
  have pos : p.toNat = n - Corp.deduct d (Corp.combine (firm n d) n true).california.tax := by
    unfold p
    omega
  rw [pos]

def paid (s : Advance.PlanSide) :=
  s.timelyByInstallmentDollars.sum + s.paidAfterLastDollars

/-- The signed balances in a successful regular-estimate request use the
    actual annual taxes rather than the prior-year installment targets. -/
theorem reported_balances (x : Advance.PlanInput) (r : Advance.PlanResult)
    (success : Advance.schedule x = .ok r) :
    ∃ t, Corp.calculate x.company = .ok t ∧
      r.federal.remainingAfterAllDollars = (t.federal.netTax : Int) - paid x.federal ∧
      r.state.remainingAfterAllDollars = (t.california.tax.toNat : Int) - paid x.state := by
  simp only [Advance.schedule] at success
  split at success
  · contradiction
  cases h : Corp.calculate x.company with
  | error msg => rw [h] at success; cases success
  | ok t =>
    rw [h] at success
    cases success
    refine ⟨t,rfl,?_⟩
    simp only [Advance.withAnnual, Advance.plan, paid]
    omega

/-- Form 1120 lines 35–36 and 100 lines 37–45. For this comparison, the
    payments in each PlanSide are the full total on line 33 or 36. Exclude
    §1062; add separately determined penalties, use tax and any CA carry
    election. Schedule targets alone do not determine a penalty. -/
theorem return_balances (x : Advance.PlanInput) (r : Advance.PlanResult) (t : Corp.Both)
    (estimates : Advance.schedule x = .ok r) (annual : Corp.calculate x.company = .ok t)
    (usPenalty useTax caCharges caCarry : Nat) :
    let us := r.federal.remainingAfterAllDollars + usPenalty
    let ca := r.state.remainingAfterAllDollars + useTax + caCharges + caCarry
    let line38 := paid x.state - useTax
    let line39 := useTax - paid x.state
    let line40 := t.california.tax.toNat - line38
    let line41 := line38 - t.california.tax.toNat
    us.toNat = t.federal.netTax + usPenalty - paid x.federal ∧
    (-us).toNat = paid x.federal - (t.federal.netTax + usPenalty) ∧
    (caCarry ≤ line41 →
      ca.toNat = line39 + line40 + caCarry + caCharges - line41 ∧
      (-ca).toNat = (line41 - caCarry) - caCharges) := by
  obtain ⟨b,h,f,s⟩ := reported_balances x r estimates
  rw [annual] at h
  cases h
  simp only [f,s]
  omega

/-- State regular tax, additional AMT, federal taxable amount, federal
    tax and combined tax. The current liability is deductible in full
    only when the accounting method and actual payments support it. -/
def taxes (n disaster : Nat) :=
  let x := firm n .currentLiabilityDeductible
  let losses := {x.state with eligibleDisaster := disaster, eligibleAMTDisaster := disaster}
  (Corp.calculate {x with state := losses}).toOption.map fun r =>
    (r.california.regular, r.california.amt, r.federal.loss.taxable, r.federal.netTax, r.netTax)

theorem ordinary_and_disaster :
    taxes 520375 0 = some (800,0,83915,17622,18422) ∧
    taxes 520376 0 = some (800,1,83915,17622,18423) ∧
    taxes 999999 0 = some (800,3190,179202,37632,41622) ∧
    taxes 1000000 0 = some (88400,0,162320,34087,122487) ∧
    taxes 1000000 5000 = some (87958,0,162408,34106,122064) := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- A cash-method company pays $20,000 to California during 2025. -/
def payments : Advance.PlanInput :=
  let tests := List.replicate 3 (0,1000000)
  ⟨firm 1000000 (.paidOrAccrued 20000),
   ⟨⟨true,0,tests⟩,⟨9250,9250,9250,9250⟩,0⟩,
   ⟨⟨true,800,tests⟩,⟨6000,8000,0,6000⟩,0⟩,true⟩

theorem separate_balances :
    (Advance.schedule payments).toOption.map (fun r =>
      (r.annualCombined, r.federal.remainingAfterAllDollars, r.state.remainingAfterAllDollars,
       r.federal.cumulativeShortOfTargetCents.sum, r.state.cumulativeShortOfTargetCents.sum)) =
      some (125360,-40,68400,0,0) := by decide +kernel

/-- Form 1120 caps the entry even where §172(a)(2)(A) provides a
    larger old carryover. Here modified income equals pre-NOL income. -/
theorem ledger_line29a (p : Int) (lots : List Loss.Lot) :
    let r := Loss.regular p lots
    let vintage := Loss.old lots
    min p.toNat r.canDeduct = Loss.debited r.use ∧
    Loss.debited r.use = p.toNat - federalBase p.toNat vintage (Loss.balance lots-vintage) ∧
    (p.toNat < r.canDeduct ↔ p.toNat < vintage) := by
  have h : Loss.old lots ≤ Loss.balance lots := by
    unfold Loss.old Loss.balance
    induction lots with
    | nil => simp
    | cons a rest ih => by_cases old : a.year < 2018 <;> simp [old] <;> omega
  have all : lots.filter (fun _ => true) = lots := by simp
  simp [all, Loss.regular, Loss.total_use, Loss.deductibleUS, Loss.absorbedUS,
    Corp.eighty, federalBase]
  omega

/-- With no state NOL, the state collects $884. Only $9,116 of the
    $100,000 old federal carryover goes on Form 1120, line 29a. -/
theorem old_loss_on_return :
    let f := {firm 10000 .currentLiabilityDeductible with state := Cases.company.state}
    (Loss.corporation ⟨f,[],[],true⟩).toOption.map (fun r =>
      (r.federal.canDeduct, Loss.debited r.federal.use,
        r.corporation.federal.loss.old, r.corporation.netTax)) =
      some (100000,9116,9116,884) := by decide +kernel

/-- Earlier vintages left in the counterfactual ledger without the pause. -/
def untouched (ls : List Loss.Lot) :=
  (ls.map (fun l => l.remaining - l.reachedIn2024)).sum

/-- Under the pause, actual utilization and hypothetical utilization
    consume different amounts. Isolate any vintage, regardless of its rank. -/
theorem later_vintages (room shadow : Nat) (older newer : List Loss.Lot) :
    (Loss.waterfall true true room shadow (older ++ newer)).drop older.length =
    Loss.waterfall true true (room - Loss.balance (older.filter Loss.Lot.protectedCA))
      (shadow - untouched older) newer := by
  induction older generalizing room shadow with
  | nil => simp [Loss.balance, untouched]
  | cons a rest ih =>
    simp only [List.cons_append, List.length_cons, Loss.waterfall, List.drop_succ_cons]
    rw [ih]
    simp only [Loss.balance, untouched, List.filter_cons, List.map_cons,
      List.sum_cons, Loss.withoutPause, Loss.entry]
    cases a.protectedCA <;> simp <;> congr 1 <;> omega

/-- Ordinary, positive opening carryovers extend by the full two or
    three years as soon as any part of that vintage would have been used. -/
theorem extension_by_vintage (room shadow : Nat) (older newer : List Loss.Lot)
    (l : Loss.Lot) (ordinary : l.protectedCA = false) (positive : 0 < l.remaining)
    (opening : l.year < 2025) :
    let r := Loss.waterfall true true room shadow (older ++ l :: newer)
    ((r.drop older.length).head?).map Loss.Debit.extendsThisPause =
      some (if l.reachedIn2024 > 0 ∨ untouched older < shadow then
        if l.year = 2024 then 2 else 3 else 0) := by
  dsimp only
  rw [later_vintages]
  simp only [Loss.waterfall, List.head?_cons, Option.map_some, Loss.entry,
    ordinary, Loss.withoutPause, Corp.extensionYears]
  grind

def junior (first : Nat) : Option (List (Option (Nat × Option Nat × Nat))) :=
  let ls := [Loss.priorLot 2023 first, Loss.priorLot 2024 300000]
  let f := firm 1000000 .currentLiabilityDeductible
  let initial := {f with state := {f.state with ordinaryNOL := 0, eligibleAMTNOL := 0}}
  (Loss.corporation ⟨initial,ls,ls,true⟩).toOption.map fun t =>
    [t.california, t.stateAMT].map fun r =>
      r.use[1]?.map fun v => (v.deniedThisYear, v.lastEligibleYear, v.left)

theorem one_dollar_extends_balance :
    junior 999999 = some [some (1,some 2046,300000),some (0,some 2044,300000)] ∧
    junior 1000000 = some [some (0,some 2044,300000),some (0,some 2044,300000)] := by
  constructor <;> rfl

/-- A newly incurred 2025 ordinary loss cannot be a 2025 carry-in.
    Apply the one-year provision to a later qualifying denial only. -/
theorem extension_for_2025 (l : Loss.Lot) (h : l.year = 2025) (denied : Bool) :
    Loss.validLot true l = false ∧
    2025 + Loss.caPeriod 2025 1 false + Corp.extensionYears l.year denied =
      if denied then 2046 else 2045 := by
  cases denied <;> simp [Loss.validLot, h, Loss.caPeriod, Corp.extensionYears]

/-- No earlier trigger or waiver. `installment` is a single estimated
    or extension payment. The return uses full liability before estimates. -/
theorem subsequent_payment (n installment : Nat) (d : Corp.StateDeduction) :
    California.Admin.electronicRequired false installment
      (Corp.combine (firm n d) n true).california.tax.toNat = true ↔
      20000 < installment ∨ 1000000 ≤ n := by
  have tax := (firm_california n d).2.2
  by_cases small : n < 1000000
  · simp only [small, ↓reduceIte] at tax
    rw [tax]
    simp [California.Admin.electronicRequired, tentative]
    omega
  · rw [after_suspension n d (by omega)]
    simp [California.Admin.electronicRequired]
    omega

/-- Section 19147(a)(3)-(4) uses the tax withheld and the income
    items subject to withholding as separate tests. -/
theorem withholding_exception (tax held net items : Nat) (paidMinimumAndSubs : Bool) :
    Advance.stateException (.withholding tax held net items paidMinimumAndSubs) = .exception false ↔
      held < tax ∧ (items < net ∨ paidMinimumAndSubs = false) := by
  simp [Advance.stateException]
  grind

/-- Full-year estimates for a continuing single franchisee, no subsidiaries.
    For a large corporation the June cumulative amount switches to this
    year's tax. The prior-year comparison controls penalty exceptions. -/
theorem june_catchup (s : Advance.PlanSide) (annual : Nat) (minimum : 800 ≤ annual) :
    let firstBase := if s.past.fullYearReturnFiled && s.past.annualLiability > 0
      then min annual (max 800 s.past.annualLiability) else annual
    let laterBase := if s.past.predecessorOrOwnTests.any (fun p => p.1 ≥ 1000000)
      then annual else firstBase
    let t := (Advance.plan true annual annual 800 s).targetsCents
    t.first = max 80000 (30 * firstBase) ∧
      t.first + t.second = max 80000 (70 * laterBase) ∧ t.third = 0 ∧
      t.sum = 100 * laterBase := by
  let a := Advance.previousTest s.past annual 800
  have bounds : 800 ≤ a ∧ a ≤ annual := by
    unfold a Advance.previousTest
    split <;> omega
  change
    let b := if Advance.large true s.past then annual else a
    let t := Advance.regularPlan true s.past annual 800
    t.first = max 80000 (30*a) ∧ t.first+t.second = max 80000 (70*b) ∧
      t.third = 0 ∧ t.sum = 100*b
  simp only [Advance.regularPlan, Advance.ordinary, Payments.Four.sum]
  split <;> simp <;> omega

section Equity
open Title

/-- A single voting class. Enter the acquirer's attributed holdings
    separately from the qualifying transfers out of the original group. -/
def shareReport (t : Takeover) : Report :=
  let owned := t.buyerBefore.voteCapitalOrOtherBps
  let acquired := t.buyerAfter.voteCapitalOrOtherBps - owned
  let prior := t.previousCountableFromOriginals.voteCapitalOrOtherBps
  let transferred := t.thisTransferFromOriginals.voteCapitalOrOtherBps
  if owned ≤ 5000 ∧ acquired > 5000 - owned then .acquirer480_1
  else if t.cohortInitial62a2Transfer.any (fun d => 19750301 ≤ d.stamp && d.stamp ≤ t.day.stamp)
      ∧ prior ≤ 5000 ∧ transferred > 5000 - prior then .entity480_2
  else .none

theorem corporate_transfer (t : Takeover) (stock : t.kind = .corporation)
    (ordinary : t.establishedExclusion = .none) :
    toReport t = shareReport t := by
  simp [toReport, shareReport, Title.control, originals, cumulative, plus, majority,
    excludedFromCount, stock, ordinary]
  grind

def affected (r : Report) (a : Asset) :=
  r == .acquirer480_1 || (r == .entity480_2 && a.belongsToExcludedCohort)

/-- At 1%, one dollar of assessed value generates one cent of annual
    tax. Only the excess over the continuing base increases the bill. -/
def parcelCents (r : Report) (a : Asset) :=
  min a.oldValueFactored a.market + if affected r a then a.market - a.oldValueFactored else 0

theorem reassessed_stock (t : Takeover) (stock : t.kind = .corporation)
    (ordinary : t.establishedExclusion = .none) (a : Asset) (standard : a.solar = none) :
    let b := reassess t a
    b.reset = affected (shareReport t) a ∧ b.basicCents = parcelCents (shareReport t) a := by
  have reset : resets t a = affected (shareReport t) a := by
    rw [← corporate_transfer t stock ordinary]
    simp [resets, toReport, affected, ordinary, standard]
    cases Title.control t <;> cases originals t <;> simp
  simp only [parcelCents, reassess, reset, California.Property.bill,
    California.Property.exemptCents, California.Property.assessedCents,
    California.Property.factoredCents, California.ppm]
  cases affected (shareReport t) a <;> simp <;> omega

theorem reported_equity (x : EntityCase) (bill : EntityBill)
    (success : evaluate x = .ok bill) :
    charges x = bill ∧
    (bill.reportNecessary = true ↔ toReport x.transfer ≠ .none ∨ x.writtenRequest.isSome) := by
  have h : charges x = bill := by
    simp only [evaluate] at success
    repeat' first | contradiction | split at success
    exact Except.ok.inj success
  refine ⟨h, ?_⟩
  rw [← h]
  simp only [charges, clock, requiredFiling]
  cases x.writtenRequest <;> cases toReport x.transfer <;> simp [earlier]

/-- The BOE-100-B penalty uses all taxes on the reappraised parcels.
    If none changed, a written request can still require the statement. -/
theorem entity_levy (x : EntityCase) (b : EntityBill) (ok : evaluate x = .ok b)
    (stock : x.transfer.kind = .corporation) (ordinary : x.transfer.establishedExclusion = .none)
    (standard : ∀ a ∈ x.parcels, a.solar = none) :
    let r := shareReport x.transfer
    let levy := (x.parcels.map (parcelCents r)).sum
    let newBases := (x.parcels.filter (affected r)).map Asset.market
    b.reportingPartyForChange = r ∧ b.annualBasicCents = levy ∧
    b.additionalLatePenaltyCentsBeforeRelief =
      if b.overdue && !x.alreadyPenalized then
        ((if newBases.isEmpty then levy else newBases.sum) + 5) / 10
      else 0 := by
  rw [← (reported_equity x b ok).1]
  let r := shareReport x.transfer
  have taxes (xs : List Asset) (clear : ∀ a ∈ xs, a.solar = none) :
      let bills := xs.map (reassess x.transfer)
      bills.map ParcelResult.basicCents = xs.map (parcelCents r) ∧
      (bills.filter ParcelResult.reset).map ParcelResult.basicCents =
        (xs.filter (affected r)).map Asset.market := by
    induction xs with
    | nil => simp
    | cons a rest ih =>
      have h := reassessed_stock x.transfer stock ordinary a (clear a (by simp))
      have hrest := ih (fun t ht => clear t (List.mem_cons_of_mem a ht))
      change (reassess x.transfer a).reset = affected r a ∧
        (reassess x.transfer a).basicCents = parcelCents r a at h
      cases chosen : affected r a <;>
        simp only [List.map_cons, List.filter_cons, h.1, chosen, Bool.false_eq_true,
          ↓reduceIte, h.2, hrest.1, hrest.2, true_and]
      simp [parcelCents, chosen]
      omega
  let bills := x.parcels.map (reassess x.transfer)
  let changed := bills.filter ParcelResult.reset
  let base := if changed.isEmpty then (bills.map ParcelResult.basicCents).sum
    else (changed.map ParcelResult.basicCents).sum
  have h := taxes x.parcels standard
  have empty := congrArg List.isEmpty h.2
  simp only [List.isEmpty_map] at empty
  refine ⟨corporate_transfer x.transfer stock ordinary, congrArg List.sum h.1, ?_⟩
  let late := (charges x).overdue
  change (match addOnce ⟨true,late,false,x.alreadyPenalized,base,false,false,false⟩ with
    | .mustAdd tenths => (tenths + 5) / 10 | _ => 0) = _
  simp only [base, changed, bills, h.1, h.2, empty, List.isEmpty_map, r, addOnce, penalty10ths, late]
  cases (charges x).overdue <;> cases x.alreadyPenalized <;> rfl

/-- `start` is the earlier of the reportable transfer and BOE's
    written request. Dates use the unadjusted calendar-day convention. -/
theorem report_window (x : EntityCase) (b : EntityBill) (ok : evaluate x = .ok b)
    (start : California.Date) (first : clock (requiredFiling x) = some start) :
    (b.filedOnTime = true ↔ ∃ f, x.effectiveFilingDate = some f ∧
      start.stamp ≤ f.stamp ∧ Home.ordinal f - Home.ordinal start ≤ 90 ∧
      x.filedWithBOE ∧ x.completeSignedUnderPerjury ∧ validSigner x.filerType x.signer) ∧
    (b.overdue = true ↔ b.filedOnTime = false ∧ Home.ordinal x.asOf > Home.ordinal start + 90) := by
  rw [← (reported_equity x b ok).1]
  constructor
  · simp only [charges, within90, first, Option.any_some]
    cases f : x.effectiveFilingDate <;> simp [requiredFiling, f]
    grind
  · simp only [charges, first, Option.map_some, Option.any_some]
    cases within90 (requiredFiling x) <;> simp <;> omega

/-- A transfers 30% of the company's votes to C. Both original
    shareholders held 50%, and the company holds the two entire parcels. -/
def firstBlock : Takeover :=
  ⟨⟨2025,3,3⟩,.corporation,⟨0,0⟩,⟨3000,0⟩,some ⟨2015,3,1⟩,⟨0,0⟩,⟨3000,0⟩,.none⟩

/-- B now transfers a block to C or to another buyer D. -/
def portfolio (sameBuyer : Bool) (block : Nat) (onDate : California.Date)
    (request : Bool := false) (exception : Carveout := .none) : EntityCase :=
  let held := if sameBuyer then firstBlock.buyerAfter else ⟨0,0⟩
  let t := {firstBlock with
    day := ⟨2025,7,1⟩, buyerBefore := held, buyerAfter := plus held ⟨block,0⟩
    previousCountableFromOriginals := cumulative firstBlock
    thisTransferFromOriginals := ⟨block,0⟩, establishedExclusion := exception }
  let personal := toReport t == .acquirer480_1
  { transfer := t
    parcels := [⟨true,none,2000000,10000000⟩,⟨false,none,6000000,25000000⟩]
    allAttributionStepTransactionsAndExclusionsResolved := true
    basicLevyOnlyAndNoDeadlineAdjustments := true
    asOf := onDate
    writtenRequest := if request then some ⟨2025,7,8⟩ else none
    filerType := if personal then none else some .corporation
    signer := if personal then .transferee else .officer
    effectiveFilingDate := if toReport t == .none && !request then none else some onDate
    filedWithBOE := true
    completeSignedUnderPerjury := true
    alreadyPenalized := false }

def propertyCharges (x : EntityCase) :=
  (evaluate x).toOption.map fun b =>
    (b.reportingPartyForChange, b.daysElapsed, b.annualBasicCents,
      b.additionalLatePenaltyCentsBeforeRelief)

theorem voting_share_boundary :
    let last : California.Date := ⟨2025,9,29⟩
    toReport firstBlock = .none ∧
    propertyCharges (portfolio true 2000 last) = some (.none,none,8000000,0) ∧
    propertyCharges (portfolio false 2001 last) = some (.entity480_2,some 90,16000000,0) ∧
    propertyCharges (portfolio true 2001 last) = some (.acquirer480_1,some 90,35000000,0) ∧
    propertyCharges (portfolio true 2001 last false .spouse63) =
      some (.acquirer480_1,some 90,8000000,0) := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- The July 8 request does not restart the July 1 event deadline.
    If neither event occurred, the request itself starts the clock. -/
theorem penalty_follows_report :
    propertyCharges (portfolio false 2001 ⟨2025,9,30⟩ true) =
      some (.entity480_2,some 91,16000000,1000000) ∧
    propertyCharges (portfolio true 2001 ⟨2025,9,30⟩ true) =
      some (.acquirer480_1,some 91,35000000,3500000) ∧
    propertyCharges (portfolio true 2000 ⟨2025,10,6⟩ true) =
      some (.none,some 90,8000000,0) ∧
    propertyCharges (portfolio true 2000 ⟨2025,10,7⟩ true) =
      some (.none,some 91,8000000,800000) := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- Section 483(c). The 60-day condition governs the notification or
    the written application. Automatic county abatement under (b)
    cannot by itself erase this legal-entity penalty. -/
theorem entity_abatement (a : Title.Appeal) (entity : a.entityPenalty = true) :
    let errorReported := a.assessorFoundErroneousBasisForBoardRequest ∧ a.notifiedBOEAndAssessorWithin60
    (abate a = .must ↔ errorReported) ∧
    (abate a = .may ↔ ¬errorReported ∧ a.completeFiledWithProperOffice ∧
      a.writtenAppealWithin60OfNotice ∧ a.boardAcceptsCauseBeyondControlCareWithoutWillfulNeglect) := by
  simp [abate, entity]
  grind

/-- A July 1, 2025 reappraisal. The current full roll has no prior
    supplemental assessments or exemptions. Signed changes are cents. -/
def julyRoll (old value : Nat) : Supp.Enrollment :=
  ⟨⟨true,.real,true,true⟩,⟨2025,7,1⟩,⟨2025,11,3⟩,⟨false,false,false,false,[]⟩,
     .entire value,some ⟨old,0,0,0⟩,none,10000,none⟩

theorem july_proration (x : Supp.Enrollment) (b : Supp.Additions) (ok : Supp.enroll x = .ok b)
    (authorized : b.authorized = true) (inTime : b.inTime = true)
    (july : x.event.month = 7) (valid : x.event.valid2025)
    (old value : Nat) (cause : x.cause = .entire value) (levy : x.currentRatePPM = 10000)
    (current : x.current = some ⟨old,0,0,0⟩) (next : x.next = none) :
    b.netTaxChangeCents = (23 * ((value : Int) - old) + 12) / 25 := by
  let diff := (value : Int) - old
  let due := (23 * diff + 12) / 25
  let portion : Supp.Portion := ⟨Supp.fiscal x.event,92,10000,diff,0,due,0 < due && due ≤ 2000⟩
  let n := ((100*diff).natAbs * 92 * 10000 + 50000000) / 100000000
  have rounded : (if 100*diff < 0 then -(n:Int) else n) = due := by
    simp only [n, due]
    split <;> omega
  have rate :
      Supp.portion (Supp.fiscal x.event) 10000 92 (.entire value) (some ⟨old,0,0,0⟩) =
        .ok (some portion) := by
    simp [diff, n] at rounded
    simp [Supp.portion, Supp.netChange, Supp.mostRecent, portion,
      show ¬ (old:Int) < 0 by omega, show ¬ (value:Int) < 0 by omega, rounded, diff]
    rfl
  have ratio : California.Property.supplemental x.event = some (92,0) := by
    simp [California.Property.supplemental, valid, july]
  have absent (y r : Nat) : Supp.portion y r 0 (.entire value) none = .ok none := rfl
  simp only [Supp.enroll, ratio, current, next, cause, levy, rate, absent] at ok
  split at ok
  · contradiction
  split at ok
  · cases ok
    simp_all
  cases ok
  exact Int.add_zero due

/-- The scheduled roll is unchanged absent a reset. For each reset,
    pass the new base and the amount previously on the regular roll
    to the supplemental enrollment, then total the separate changes. -/
def supplementalCents (sameBuyer : Bool) (block : Nat) : Option Int := do
  let x := portfolio sameBuyer block ⟨2025,9,29⟩
  let assessment ← (evaluate x).toOption
  let bills ← (x.parcels.zip assessment.parcels).mapM fun (a,b) =>
    if b.reset then
      (Supp.enroll (julyRoll a.oldValueFactored b.base)).toOption.map Supp.Additions.netTaxChangeCents
    else some 0
  return bills.sum

theorem supplement_for_equity :
    supplementalCents true 2000 = some 0 ∧
    supplementalCents false 2001 = some 7360000 ∧
    supplementalCents true 2001 = some 24840000 := by
  decide +kernel

/-- §51(a) values an unchanged assessment at the lien date. §64
    reappraises only the interests affected by the transfer. Keep the
    continuing factored base even during a temporary decline in value. -/
def onRoll (t : Takeover) (a : Asset) (enrolled : Nat) : Asset :=
  if resets t a then a else {a with market := enrolled}

/-- Whole taxable parcels at the 1% basic rate. Supply one verified
    taxable roll value in dollars per parcel, in the same order.
    For the no-change §482(b) penalty use the roll in effect at expiry
    of the 90 days. The caller verifies the dates, assessment units,
    roll corrections and actual full cash values on the transfer date.
    The §51(a) ceiling here applies to the continuing roll. -/
def evaluateWithRoll (x : EntityCase) (enrolled : List Nat) : Except String EntityBill :=
  let pairs := x.parcels.zip enrolled
  if x.parcels.length = enrolled.length ∧ pairs.all (fun p => p.2 ≤ p.1.oldValueFactored) then
    evaluate {x with parcels := pairs.map (fun p => onRoll x.transfer p.1 p.2)}
  else .error "Provide one taxable roll value per parcel within its existing factored base"

/-- At 1%, the annual tax in cents equals the taxable value in dollars. -/
def rollAssessment (t : Takeover) (a : Asset) (enrolled : Nat) : ParcelResult :=
  if resets t a then ⟨true,a.market,100*a.market,a.market⟩
  else ⟨false,a.oldValueFactored,100*enrolled,enrolled⟩

theorem parcel_on_roll (t : Takeover) (a : Asset) (enrolled : Nat)
    (ceiling : enrolled ≤ a.oldValueFactored) :
    reassess t (onRoll t a enrolled) = rollAssessment t a enrolled := by
  have unchanged : resets t {a with market := enrolled} = resets t a := rfl
  cases reset : resets t a <;>
    simp [rollAssessment, onRoll, reassess, reset, unchanged, California.Property.bill,
      California.Property.assessedCents, California.Property.exemptCents,
      California.Property.factoredCents, California.ppm] <;> omega

/-- Use the annual levy on reappraised interests for a change.
    For a request without a change, use the tax on the effective roll.
    The amounts below precede abatement and cover basic tax only. -/
theorem entity_on_roll (x : EntityCase) (enrolled : List Nat) (b : EntityBill)
    (ok : evaluateWithRoll x enrolled = .ok b) :
    let entries := (x.parcels.zip enrolled).map (fun p => rollAssessment x.transfer p.1 p.2)
    let changed := entries.filter ParcelResult.reset
    let lateBase := if changed.isEmpty then enrolled.sum else (changed.map ParcelResult.basicCents).sum
    x.parcels.length = enrolled.length ∧ b.parcels = entries ∧
    b.reportingPartyForChange = toReport x.transfer ∧
    b.annualBasicCents = (entries.map ParcelResult.basicCents).sum ∧
    b.additionalLatePenaltyCentsBeforeRelief =
      if b.overdue && !x.alreadyPenalized then (lateBase + 5) / 10 else 0 := by
  simp only [evaluateWithRoll] at ok
  split at ok
  next valid =>
    let pairs := x.parcels.zip enrolled
    let y : EntityCase := {x with parcels := pairs.map (fun (p : Asset × Nat) => onRoll x.transfer p.1 p.2)}
    let entries := pairs.map (fun p => rollAssessment x.transfer p.1 p.2)
    have source : charges y = b := (reported_equity y b ok).1
    have rows : y.parcels.map (reassess y.transfer) = entries := by
      simp only [y, entries, List.map_map]
      apply List.map_congr_left
      intro p hp
      exact parcel_on_roll _ _ _ (of_decide_eq_true (List.all_eq_true.mp valid.2 p hp))
    have still (xs : List Asset) (values : List Nat) (equal : xs.length = values.length) :
        let rs := (xs.zip values).map (fun p => rollAssessment x.transfer p.1 p.2)
        (rs.filter ParcelResult.reset).isEmpty → rs.map ParcelResult.basicCents = values := by
      induction xs generalizing values with
      | nil => cases values <;> simp_all
      | cons a tail ih =>
        cases values with
        | nil => simp at equal
        | cons n rest =>
          have tailEq := ih rest (by simpa using equal)
          cases selected : resets x.transfer a <;>
            simp [rollAssessment, selected] at * <;> grind
    rw [← source]
    refine ⟨valid.1, rows, rfl, congrArg (fun rs => (rs.map ParcelResult.basicCents).sum) rows, ?_⟩
    let changed := entries.filter ParcelResult.reset
    let used := if changed.isEmpty then (entries.map ParcelResult.basicCents).sum
      else (changed.map ParcelResult.basicCents).sum
    have basis : used = if changed.isEmpty then enrolled.sum
        else (changed.map ParcelResult.basicCents).sum := by
      unfold used
      split
      · rw [still _ _ valid.1 (by assumption)]
      · rfl
    let late := (charges y).overdue
    let raw := y.parcels.map (reassess y.transfer)
    let picked := raw.filter ParcelResult.reset
    let base := if picked.isEmpty then (raw.map ParcelResult.basicCents).sum
      else (picked.map ParcelResult.basicCents).sum
    change (match addOnce ⟨true,late,false,x.alreadyPenalized,base,false,false,false⟩ with
      | .mustAdd tenths => (tenths+5)/10 | _ => 0) = _
    have eqBase : base = used := by simp only [base, picked, raw, rows, used, changed]
    rw [eqBase, basis]
    simp only [addOnce, penalty10ths, late]
    cases (charges y).overdue <;> cases x.alreadyPenalized <;> rfl
  next => contradiction

/-- One office building. July 1 market value is $5m, factored base $6m.
    No original coowners or exclusions. BOE requests a statement on
    July 1. No statement has been filed by September 30 (day 91). -/
def julyOffice (stake : Nat) : EntityCase :=
  ⟨⟨⟨2025,7,1⟩,.corporation,⟨0,0⟩,⟨stake,0⟩,none,⟨0,0⟩,⟨0,0⟩,.none⟩,
   [⟨false,none,6000000,5000000⟩],true,true,⟨2025,9,30⟩,some ⟨2025,7,1⟩,
   some .corporation,.officer,none,false,false,false⟩

theorem july_decline :
    let view (r : Except String EntityBill) := r.toOption.map fun b =>
      (b.reportingPartyForChange,b.annualBasicCents,b.additionalLatePenaltyCentsBeforeRelief)
    view (evaluate (julyOffice 5000)) = some (.none,5000000,500000) ∧
    view (evaluateWithRoll (julyOffice 5000) [6000000]) = some (.none,6000000,600000) ∧
    view (evaluateWithRoll (julyOffice 5001) [6000000]) = some (.acquirer480_1,5000000,500000) ∧
    view (evaluateWithRoll (julyOffice 5000) [4000000]) = some (.none,4000000,400000) ∧
    view (evaluateWithRoll (julyOffice 5000) []) = none ∧
    view (evaluateWithRoll (julyOffice 5000) [6000001]) = none := by
  decide +kernel

end Equity

#print axioms line29a
#print axioms regular1120
#print axioms regular1120_at_most
#print axioms line22
#print axioms scheduleP8
#print axioms scheduleP15
#print axioms line30
#print axioms firm_accepted
#print axioms firm_california
#print axioms minimum_after_losses
#print axioms after_suspension
#print axioms federal_after_state
#print axioms reported_balances
#print axioms return_balances
#print axioms ordinary_and_disaster
#print axioms separate_balances
#print axioms ledger_line29a
#print axioms old_loss_on_return
#print axioms later_vintages
#print axioms extension_by_vintage
#print axioms one_dollar_extends_balance
#print axioms extension_for_2025
#print axioms subsequent_payment
#print axioms withholding_exception
#print axioms june_catchup
#print axioms corporate_transfer
#print axioms reassessed_stock
#print axioms reported_equity
#print axioms entity_levy
#print axioms report_window
#print axioms voting_share_boundary
#print axioms penalty_follows_report
#print axioms entity_abatement
#print axioms july_proration
#print axioms supplement_for_equity
#print axioms parcel_on_roll
#print axioms entity_on_roll
#print axioms july_decline

end TaxLaw.CorporationAmounts
