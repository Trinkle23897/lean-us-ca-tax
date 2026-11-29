import TaxLaw.Prepare
import TaxLaw.Standard

namespace TaxLaw.Personal
open TaxCode.Individual Lean

def taxId (x : Input) (h : Household) :=
  x.elections.headEmploymentSSN || (h.filing == .mfj && x.elections.spouseEmploymentSSN)

def older (h : Household) :=
  if h.filing == .mfj then max h.head.age ((h.spouse.map Person.age).getD 0) else h.head.age

theorem older_student (d : Dependent) (age : Nat)
    (over : age < d.age) (healthy : d.disabled = false) :
    California.qualifyingAge d age = false := by
  simp [California.qualifyingAge, healthy, show ¬ d.age < age by omega]

theorem age_exception (d : Dependent) (age : Nat) (disabled : d.disabled = true) :
    California.qualifyingAge d age = true := by simp [California.qualifyingAge, disabled]

def extraCreditPay (x : Input) (f : FilingCredit.ExcludedPay → Nat) :=
  (x.credits.family?.map (fun d => d.total f)).getD 0

def identifyChild (x : Input) (h : Household) :=
  (x.credits.family?.map FilingCredit.Details.admitCTC).getD (taxId x h)

def earnedCredit (x : Input) (h : Household) (earned agi : Int) (kin : Option (List Kin.Qualifications)) : Int :=
  let e := x.elections
  if !e.headEmploymentSSN || (h.filing == .mfj && !e.spouseEmploymentSSN) ||
     x.credits.ineligibleForEIC || !x.credits.family?.all FilingCredit.Details.admitEIC || has2555 x ||
     D.disqualifiedIncome h + x.credits.otherDisqualifyingInvestment > D.eicInvestmentLimit then 0
  else if let some found := kin then
    let n := min 3 (found.filter (·.usEarnedChild)).length
    let apart := (x.kin.map (·.apart)).getD .noException
    let status := (x.kin.map (fun k => Kin.statusFor32 k h.filing)).getD h.filing
    let present := (found.filter (·.qualifyingBeforeSSN)).length
    let age := (x.kin.map (fun k => Kin.filerAge32 k.headBorn ||
      k.jointSpouseBorn.any Kin.filerAge32)).getD
      (D.ageOk h.head || (h.filing == .mfj && h.spouse.any D.ageOk))
    if Kin.eligibleSeparate status apart present && (present > 0 || (age && !h.canBeClaimedAsDependent)) then
      D.eicWorksheet n (h.filing == .mfj) earned agi
    else 0
  else
    let kids := h.dependents.filter (fun d => California.qualifyingAge d (older h) && d.monthsWithTaxpayer > 6)
    if h.filing != .mfs && !h.canBeClaimedAsDependent &&
        (!kids.isEmpty || D.ageOk h.head || (h.filing == .mfj && h.spouse.any D.ageOk)) then
      D.eicWorksheet (min 3 (kids.filter (·.ssn)).length) (h.filing == .mfj) earned agi
    else 0

theorem foreign_no_eic (x : Input) (h : Household) (earned agi : Int)
    (kin : Option (List Kin.Qualifications)) (he : has2555 x = true) :
    earnedCredit x h earned agi kin = 0 := by simp [earnedCredit, he]

def counts (x : Input) (h : Household) (kin : Option (List Kin.Qualifications)) : D.CtcCounts :=
  if !x.credits.family?.all FilingCredit.Details.admitODC then ⟨0,0⟩
  else if let some found := kin then
    let n := (found.filter (fun q => q.under17 && q.social)).length
    D.ctcCounts (identifyChild x h) n 0 (h.dependents.length - n)
  else
    let kids := h.dependents.filter fun d => D.isCtcChild d && California.qualifyingAge d (older h)
    let ssn := (kids.filter (·.ssn)).length
    D.ctcCounts (identifyChild x h) ssn (kids.length-ssn) (h.dependents.length-kids.length)

def savings (x : Input) (h : Household) : List (Int × Int) :=
  let c := x.credits
  let head := D.saverEligible h.head.age h.canBeClaimedAsDependent c.headStudent
  let spouse := h.spouse.any fun p => D.saverEligible p.age x.base.california.spouseDependent c.spouseStudent
  (if head then [(h.retirementContributions-c.spouseSavings, (c.headSaverDistributions : Int))] else []) ++
    (if spouse then [((c.spouseSavings : Int), (c.spouseSaverDistributions : Int))] else [])

-- Form 8880: cap each column on line 6, ADD on line 7, then
-- multiply once on line 10. Rounding twice can change the credit.
def saver8880 (f : Filing) (magi : Int) (pairs : List (Int × Int)) :=
  let contributions := (pairs.map fun p => min (D.pos (p.1 - p.2)) 2000).sum
  roundDollar (contributions * D.saverPercent f magi) 100

structure Health where
  premiumCredit : Int
  repayment : Int
  netCredit : Int
  deriving ToJson, Repr

def health (f : Filing) (poverty income premium advances : Int) : Health :=
  ⟨premium, D.excessAptcTax2025 (f == .single) poverty income advances premium, max 0 (premium-advances)⟩

theorem no_double_premium (f : Filing) (poverty hi allowed advance : Int) :
    let t := health f poverty hi allowed advance
    0 < t.repayment → t.netCredit = 0 := by
  simp only [health, D.excessAptcTax2025, D.pos]; split <;> omega

def health2025 (x : Input) (h : Household) (magi ss : Int) : Health :=
  let size := h.persons + h.dependents.length
  let F := D.fpl2024 size
  let hi := magi + h.taxExemptInterest + h.socialSecurity - ss
  let ptc := if h.filing == .mfs || h.canBeClaimedAsDependent || x.base.california.spouseDependent then 0
             else D.ptcForm2025 F h.benchmarkPremium h.marketplacePremium hi
  health h.filing F hi ptc x.credits.premiumAdvances

def creditInputs (x : Input) (h : Household) (agi magi fica ftc ptc : Int) (kin : Option (List Kin.Qualifications)) :
    D.CreditInputs × D.EduResult :=
  let c := counts x h kin
  let earned := h.wages + h.seIncome - A.halfSeTax h
  let eic := earnedCredit x h (earned + extraCreditPay x FilingCredit.ExcludedPay.eic) agi kin
  let for8812 := earned + extraCreditPay x FilingCredit.ExcludedPay.actc
  let edu := D.education2025 h.filing magi h.qualifiedTuition x.credits.lifeLearningExpenses
    (x.credits.limitedAOTCRefund || x.child.isSome)
  let recipients := h.dependents.filter fun d => D.isCareIndividual d && d.monthsWithTaxpayer > 6
  let persons := (kin.map fun qs => (qs.filter (·.care)).length).getD recipients.length
  let careStatus := if h.filing == .mfs && x.kin.any Kin.careAsUnmarried then .single else h.filing
  let cd := D.cdcc2025 careStatus persons h.childCareExpenses x.credits.excludedDependentCare
    (earned-h.wagesSpouse) h.wagesSpouse agi
  let inputs : D.CreditInputs :=
    { foreignTax := ftc, cdcc := cd, educationNonref := edu.aotcNonrefundable + edu.llc,
      saver := saver8880 h.filing magi (savings x h),
      ctc := D.ctcAfterPhaseout h.filing magi c,
      actcCap := if has2555 x then 0 else D.actcCapA h.filing magi c,
      actcX := D.actcEarnedAmount c for8812 fica eic, eic,
      aotcRefundable := edu.aotcRefundable, ptcNet := ptc }
  (inputs, edu)

theorem foreign_no_actc (x : Input) (h : Household) (agi magi fica ftc ptc tax : Int) (kin : Option (List Kin.Qualifications))
    (he : has2555 x = true) :
    (D.applyCreditsDetail tax (creditInputs x h agi magi fica ftc ptc kin).1).actc = 0 := by
  simp only [D.applyCreditsDetail, creditInputs, he, ↓reduceIte, D.pos]; omega

/-- Form 8960 line 5a includes the allowed capital loss. Line 12 floors
    the entire net investment income only after associated deductions. -/
def niit (h : Household) (magi other : Int) (ledger : Option Investment.Ledger) :=
  let income := match ledger with
    | some m => Investment.net m
    | none => (h.taxableInterest + h.ordinaryDividends + A.capitalGainLine h + other).toNat
  Investment.due (.filer h.filing magi 0 0) income

theorem niit_threshold (h : Household) (magi other : Int) (l : Option Investment.Ledger)
    (low : magi ≤ A.niitThreshold h.filing) : niit h magi other l = 0 := by
  have z : (magi - A.niitThreshold h.filing).toNat = 0 := by omega
  simp [niit, Investment.due, Investment.exempt, Investment.base, Investment.adjusted, z,
    Investment.dollars, roundDollar]

theorem investment_lines (h : Household) (agi : Int) (excluded : Nat) (l : Investment.Ledger) :
    niit h (agi + excluded) 0 (some l) =
      Investment.due (.filer h.filing agi excluded 0) (Investment.net l) := by
  simp [niit, Investment.due, Investment.exempt, Investment.base, Investment.adjusted]

/-- Keep the two existing readings of §24(d),(h)(4),(h)(5) visible.
    Reject disagreement on the reported return unless expressly selected. -/
structure RefundComparison where
  upstream : Int
  schedule8812 : Int
  deriving Repr, ToJson, DecidableEq

def RefundComparison.selected (r : RefundComparison) (policy : ChildPolicy) :=
  if policy = .schedule8812 then r.schedule8812 else r.upstream

def RefundComparison.resolved (r : RefundComparison) (policy : ChildPolicy) :=
  policy != .requireAgreement || r.upstream == r.schedule8812

theorem actc_dispute (r : RefundComparison) :
    r.resolved .requireAgreement = true ↔ r.upstream = r.schedule8812 := by
  simp [RefundComparison.resolved]

structure Audit where
  itemizing : Bool
  line1b : Int
  line2a : Int
  rawAMTI : Int
  exemptionSixteenths : Int
  taxableExcessSixteenths : Int
  reg28 : Int
  amt28 : Int
  grossTentative : Int
  regularFTC : Int
  alternativeFTC : Nat
  netTentative : Int
  health : Health
  minimumCredit : Int
  minimumCarry : Int
  earlyTax : Nat
  lossCarryRegular : Capital.Gains
  actcComparison : RefundComparison
  qualifiedBusinesses? : Option QBI.Deduction
  deriving ToJson, Repr

structure Federal where
  line : Line
  audit : Audit
  deriving ToJson, Repr

def investmentExpense (e : Events) : Int :=
  (e.investmentLoan?.map (fun m => (m.us.allowed:Int))).getD 0

def interestAdjustment (e : Events) (it : Bool) : Int :=
  if it then (e.homeLoan?.map (·.federal.difference)).getD 0 +
    (e.investmentLoan?.map (fun m => (m.us.allowed:Int) - m.usAMT.allowed)).getD 0
  else 0

theorem interest_amt (e : Events) (m : Interest.Sides Interest.Limitation)
    (home : Interest.LoanReport) (a : e.homeLoan? = some home)
    (b : e.investmentLoan? = some m) :
    interestAdjustment e false = 0 ∧
    -(home.federal.regular:Int) - investmentExpense e + interestAdjustment e true =
      -(home.federal.minimum:Int) - m.usAMT.allowed := by
  simp [investmentExpense,interestAdjustment,Interest.Money.difference,a,b]; omega

/-- Insert Form 8962 before AMT, foreign credits, and deduction election. -/
abbrev PremiumMethod := Input → Household → Int → Int → Health

-- Form 8960 line 13 has its own PFIC and CFC adjustment. Keep the
-- ordinary 1040/540 AGI and every credit based on that AGI unchanged.
-- Extra Schedule A line 16 on the restoration-deduction path only.
-- Keeping it separate prevents a change to AGI, NIIT or state deductions.
def federalWithLine16 (extra : Option Nat) (care : Option (Filing × California.Care)) (change13 : Int) (plan : PremiumMethod) (x : Input) (p : Prepared) (it : Bool) : Federal :=
  let e := p.events
  let h := withScheduleCQbi p.h
  let f := h.filing
  let b := deductions x e.excludedWages it
  let steps := Personal.agiSteps x h
  let agi := steps.agi - e.excludedWages
  let magi := steps.agi
  let std := Standard.standard h {b with spouseItemizes := f == .mfs && it}
    p.state.spouseDependent p.state.items.dependentExtraEarned +
    Definitions.spouseExtra f it x.elections.separateSpouse?
  let disaster := (e.casualties?.map (·.federal.usableEitherElection)).getD 0
  let otherLoss := (e.casualties?.map (·.federal.additionalIfItemizing)).getD 0
  let baseItems := B.itemized h agi b + (e.gift.map (·.federal.propertyUsed)).getD 0 + otherLoss +
    (e.donations?.map (·.federal.beforeItemization)).getD 0 + investmentExpense e
  let itm := match extra with | none => baseItems | some n => baseItems + (n : Int)
  let deduction := if it then itm else std
  -- §63(b)(8),(d)(2). Keep disaster loss separate from
  -- standard deduction so the AMT addback does not erase it.
  let below := B.belowTheLine h agi b + disaster
  let qBase := max 0 (agi-deduction-below)
  let gains := B.netCapitalGain h
  let worksheet := x.businessDeduction?.map (QBI.worksheet f qBase.toNat gains.toNat)
  let qbi := (worksheet.map (fun z => (z.total:Int))).getD (B.qbiDeduction h qBase gains b)
  let rawTI := agi - deduction - below - qbi
  let ti := max 0 rawTI
  -- The 28% worksheets also subtract unused long-term losses.
  let losses := (p.opening.map History.Opening.losses).getD {}
  let reg := schedule h ti x.classes (e.stock.rate28 - losses.federal.long.toNat) e.amounts.regular
  let alt := schedule h ti x.alternativeClasses (e.stock.rate28 - losses.federalAMT.long.toNat) e.amounts.alternative
  -- Elections affect the rate worksheet only. Gross dividends, realized
  -- gains, capital-loss carry, AGI and the California base remain intact.
  let reg := (e.investmentLoan?.map (fun m => Interest.afterElection reg m.us.election)).getD reg
  let alt := (e.investmentLoan?.map (fun m => Interest.afterElection alt m.usAMT.election)).getD alt
  let regular := (match x.child with
    | some k => Family.childTax k.us f ti it
    | none => Foreign.regular e.excludedWages reg) + (e.parentTax : Int)
  let line1b := rawTI + B.seniorDeduction h magi b
  let line2a := if it then B.saltDeduction h magi else std
  let recovered := (e.localTaxes?.map SALT.Split.refundInIncome).getD 0
  let amti := line1b + line2a - recovered + e.option.exerciseAddition + e.stock.amtPreference +
    e.disposition2k + x.otherFederalAMTI + interestAdjustment e it
  let te := C.taxableExcessQ f amti
  let tmt := Foreign.tentative e.excludedWages te reg alt
  let health := plan x h magi steps.ss
  let regWithRepay := regular + health.repayment
  let (ftc, aftc) := Foreign.relief x.foreignCredit regWithRepay.toNat tmt.toNat
  let netTMT := max 0 (tmt - aftc)
  let amt := Capital.addedTax tmt aftc regular health.repayment ftc
  let before := regWithRepay + amt
  -- §3121(a)(22). Compensation on a statutory option disposition is
  -- not added to the Social Security or Medicare wage bases.
  let payroll := e.selfEmployment?
  let se := (payroll.map SE.tax).getD (A.seTax h)
  let half := (payroll.map SE.adjustment).getD (A.halfSeTax h)
  let fica := (x.wageBases.map Wages.estimatedFICA).getD (ficaEmployee x.base.household) + half
  let (inputs, edu) := creditInputs x h agi magi fica ftc health.netCredit e.kin
  -- A service-by-service Form 2441 may include a disabled spouse,
  -- deemed student earnings, or a birthday during the year. Use
  -- that schedule *before* applying the credit ordering and limits.
  let inputs := match care with
    | none => inputs
    | some (status,k) =>
      let credit := D.cdcc2025 status k.persons k.expenses k.excludedBenefits
        k.ownEarnings k.jointSpouseEarnings agi
      {inputs with cdcc := credit + k.priorYearCredit}
  let cr := D.applyCreditsDetail before inputs
  let kids := (counts x h e.kin).children
  let childPart := min cr.ctcUsed (max 0 (D.ctcPerChild * kids - D.ctcReduction f magi))
  let form := if has2555 x then 0 else max 0 (min (D.actcPerChildCap * kids)
    (min inputs.actcX (max 0 inputs.ctc - cr.ctcUsed)))
  let choices := RefundComparison.mk cr.actc form
  let actc := choices.selected x.elections.childPolicy
  let refundable := cr.refundable - cr.actc + actc
  let historic := (p.opening.bind History.Opening.credits).map (·.federal.available)
  let available := (historic.getD x.credits.priorAMTAvailable8801Line21 : Int)
  let k := Capital.minimumCredit available (regWithRepay - cr.nonrefundable) netTMT
  let nonref := cr.nonrefundable + k
  let after := before - nonref
  let ni := niit h (if change13 == 0 then magi else magi+change13) (x.otherInvestmentNet - if it then investmentExpense e else 0) x.investment
  let early := (e.early.map Early.Tax.federalTax).getD 0
  let med := (payroll.map SE.Earnings.additionalMedicare).getD (Wages.extraMedicare x.base.household x.wageBases)
  let total := after + se + med + ni + early + (e.hsa.map HSA.Effects.additionalTax).getD 0
  let line : Line :=
    { agi, taxableSocialSecurity := steps.ss, standardDeduction := std, itemized := itm, deduction,
      belowTheLine := below, qbiDeduction := qbi, taxableIncome := ti, regularTax := regular,
      amt, taxBeforeCredits := before, nonrefundableCredits := nonref, incomeTaxAfterCredits := after,
      seTax := se, additionalMedicare := med, niit := ni, totalTax := total,
      refundableCredits := refundable, netTax := total - refundable, ctc := childPart,
      odc := cr.ctcUsed - childPart, actc, eitc := inputs.eic, cdcc := cr.cdcc,
      aotc := min cr.education edu.aotcNonrefundable + edu.aotcRefundable,
      llc := cr.education - min cr.education edu.aotcNonrefundable, saver := cr.saver, ptc := health.premiumCredit }
  let audit := Audit.mk it line1b line2a amti (C.exemptionQ f (C.amtiQ f amti)) te reg.r28 alt.r28 tmt
    cr.foreignTax aftc netTMT health k (available-k) early (e.amounts.regular.carry f line1b) choices worksheet
  ⟨line, audit⟩

def federalWorksheet := federalWithLine16 none
def federal8960 := federalWorksheet none
def federalWith := federal8960 0
def federal := federalWith health2025

theorem payroll_unchanged (x : Input) (p : Prepared) (itemize : Bool) :
    (federal x p itemize).line.additionalMedicare =
      (p.events.selfEmployment?.map SE.Earnings.additionalMedicare).getD
        (Wages.extraMedicare x.base.household x.wageBases) := rfl

theorem two_schedules (x : Input) (p : Prepared) (it : Bool) (w : SE.Earnings)
    (on : p.events.selfEmployment? = some w) :
    (federal x p it).line.seTax = w.first.tax + w.spouse.tax := by
  change (p.events.selfEmployment?.map SE.tax).getD _ = _
  rw [on]; rfl

theorem taxable_floor (x : Input) (p : Prepared) (itemize : Bool) :
    let l := (federal x p itemize).line
    l.taxableIncome = max 0 (l.agi - l.deduction - l.belowTheLine - l.qbiDeduction) := by rfl

theorem income_neutral (x : Input) (p : Prepared) (i j : Bool) :
    (federal x p i).line.agi = (federal x p j).line.agi ∧
    (federal x p i).line.taxableSocialSecurity = (federal x p j).line.taxableSocialSecurity := by
  exact ⟨rfl, rfl⟩

def cheaper (a b : Federal) : Federal :=
  if a.line.netTax < b.line.netTax ||
      (a.line.netTax == b.line.netTax && a.line.deduction ≥ b.line.deduction) then a else b

theorem minimum_election (a b : Federal) :
    (cheaper a b).line.netTax = min a.line.netTax b.line.netTax := by
  unfold cheaper; split <;> simp_all <;> omega

structure Output where
  events : Events
  federal : Federal
  california : California.StateLine
  netTax : Int
  transition? : Option History.Closing
  deriving ToJson, Repr

def closeYear (op : History.Opening) (p : Prepared) (us : Federal) (ca : California.StateLine) : History.Closing :=
  let f := p.h.filing
  let e := p.events
  let u := us.line
  let raw := u.agi - u.deduction - u.belowTheLine - u.qbiDeduction
  let no151 := e.amounts.regular.carry f raw
  let total := fun (g : Capital.Gains) => g.short + g.long
  let gains : History.Balances :=
    ⟨us.audit.lossCarryRegular, e.amounts.alternative.carry f us.audit.rawAMTI,
     History.stateLoss f ⟨total e.stateAmounts.regular, ca.worldAGI - ca.deduction⟩,
     History.stateLoss f ⟨total e.stateAmounts.alternative, ca.worldAMTI⟩⟩
  let use := us.audit.minimumCredit.toNat
  let left := us.audit.minimumCarry.toNat
  let s := p.state.claims
  let care := (s.care.map (fun k => California.careCredit k f u.agi)).getD 0
  let room := Minimum.stateRoom s care (ca.source.regular - ca.exemptionCredit + p.state.otherTax34) ca.source.tmt
  ⟨op, gains, if no151 = gains.federal then none else some no151,
    ⟨use + left, use, left⟩, Minimum.credit s.priorAMT room⟩

def finish (x : Input) (p : Prepared) (us : Federal) : Output :=
  let ca := California.individual p.stateHousehold p.state us.line.agi us.line.taxableSocialSecurity x.base.californiaItemize
  -- Under the coordinated state election the non-selected standard
  -- deduction for MFS is legally zero when either spouse itemizes.
  let line := { ca with standardDeduction :=
    if p.stateHousehold.filing == .mfs && ca.itemizing then 0 else ca.standardDeduction }
  ⟨p.events, us, line, us.line.netTax + line.netTax, p.opening.map fun h => closeYear h p us line⟩

theorem election_delta (x : Input) (p : Prepared) (i j : Bool) :
    let a := federal x p i
    let b := federal x p j
    (finish x p a).netTax - (finish x p b).netTax = a.line.netTax - b.line.netTax := by
  have eq := income_neutral x p i j
  simp only [finish, eq.1, eq.2]; omega

def combineElections (x : Input) (p : Prepared) (us : Bool → Federal) : Output :=
  let u := match x.base.federalItemize with
    | some e => us e
    | none => cheaper (us false) (us true)
  finish x p u

def compute8960 (change13 : Int) (plan : PremiumMethod) (x : Input) (p : Prepared) : Output :=
  combineElections x p (federal8960 change13 plan x p)

def computeWith := compute8960 0
def compute := computeWith health2025

def checkOutput (x : Input) (p : Prepared) (t : Output) : Except String Output := do
  if !t.federal.audit.actcComparison.resolved x.elections.childPolicy then
    throw "ACTC readings differ. Review Schedule 8812 and IRC §24(d),(h). Explicit choice required."
  -- An age given to the nearest completed year cannot resolve a tie.
  let age := older p.h
  if x.kin.any (fun k => k.agiForCompetition.any (· != t.federal.line.agi)) then
    throw "Tiebreaker AGI differs from the final federal return"
  if x.kin.isNone && p.h.dependents.any (fun d => !d.disabled && age == d.age &&
      (age < 17 || ((age < 19 || (age < 24 && d.student)) &&
        t.federal.line.agi < (D.eicParams 3).co true))) then
    throw "Ages in whole years cannot establish the younger-than-filer condition"
  California.checkState p.stateHousehold p.state x.base.californiaItemize t.california
  return t

private def computeChecked (plan : PremiumMethod) (x : Input) (p : Prepared) (change13 := (0:Int)) :=
  checkOutput x p (compute8960 change13 plan x p)

def calculateWith (plan : PremiumMethod) (x : Input) : Except String Output := do
  let p ← prepare x
  computeChecked plan x p

def calculateSale (x : Input) (regular alternative : Capital.Gains) (change13 := (0:Int)) : Except String Output := do
  let p ← prepareBook x (some (regular,alternative))
  computeChecked health2025 x p change13

def calculate := calculateWith health2025

theorem no_unresolved_amount (x : Input) (why : String) (h : prepare x = .error why) :
    calculate x = .error why := by unfold calculate calculateWith; rw [h]; rfl

theorem selected_return (x : Input) (r : Output) (ok : calculate x = .ok r) :
    ∃ p, prepare x = .ok p ∧ compute x p = r := by
  unfold calculate calculateWith at ok
  cases setup : prepare x with
  | error m => simp [setup,Bind.bind,Except.bind] at ok
  | ok p =>
    refine ⟨p,rfl,?_⟩
    simp only [setup,Bind.bind,Except.bind] at ok
    unfold computeChecked checkOutput at ok
    dsimp only at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    have exactSheet : compute x p = r := by
      cases test : California.checkState p.stateHousehold p.state x.base.californiaItemize
                   (compute8960 0 health2025 x p).california <;>
        simp [test,Bind.bind,Except.bind] at ok
      exact Except.ok.inj ok
    exact exactSheet

theorem final_worksheets (x : Input) (r : Output) (ok : calculate x = .ok r) :
    ∃ p, prepare x = .ok p ∧ finish x p r.federal = r ∧
      (r.transition? = none → p.opening = none) := by
  obtain ⟨p,ready,rfl⟩ := selected_return x r ok
  refine ⟨p,ready,rfl,?_⟩
  cases g : p.opening <;> simp [compute,computeWith,compute8960,combineElections,finish,g]

theorem charged_return (x : Input) (r : Output) (ok : calculate x = .ok r) :
    ∃ p i, prepare x = .ok p ∧ finish x p (federal x p i) = r := by
  obtain ⟨p,ready,rfl⟩ := selected_return x r ok
  unfold compute computeWith compute8960 combineElections
  cases x.base.federalItemize with
  | some i => exact ⟨p,i,ready,rfl⟩
  | none =>
    dsimp only
    unfold cheaper
    split
    · exact ⟨p,false,ready,rfl⟩
    · exact ⟨p,true,ready,rfl⟩

theorem net_balance (x : Input) (p : Prepared) :
    let t := compute x p
    t.netTax = t.federal.line.netTax + t.california.netTax := by rfl

def separatePair (a b : Input) : Except String (Output × Output) := do
  if a.base.household.filing != .mfs || b.base.household.filing != .mfs ||
      a.base.federalItemize != b.base.federalItemize ||
      a.base.californiaItemize != b.base.californiaItemize then
    throw "Coordinate both separate returns after community-property allocation"
  if a.elections.separateSpouse?.any (fun s => !s.filingOwnReturn) ||
      b.elections.separateSpouse?.any (fun s => !s.filingOwnReturn) then
    throw "Paired returns contradict a claim that the spouse is not filing"
  if !a.base.household.dependents.isEmpty || !b.base.household.dependents.isEmpty then
    throw "Use kin and shared anonymous person keys for paired dependency claims"
  let left ← calculate a
  let right ← calculate b
  if Kin.overlap (left.events.kin.getD []) (right.events.kin.getD []) then
    throw "Both separate returns assign the same tax benefit to the same person"
  return (left,right)
end TaxLaw.Personal
