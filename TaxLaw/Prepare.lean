import TaxLaw.History
import TaxLaw.SocialBenefits
import TaxLaw.PensionEvents
import TaxLaw.PaidTaxes
import TaxLaw.Casualty
import TaxLaw.TableUse
import TaxLaw.Investment
import TaxLaw.InvestmentDebt
import TaxLaw.Foreign
import TaxLaw.Alimony
import TaxLaw.StockRollover
import TaxLaw.JointWork
import TaxLaw.QBIAccount
import TaxLaw.Donations
import TaxLaw.Savings
import TaxLaw.FamilyYear
import TaxLaw.Trades
import TaxLaw.OptionSource
import TaxLaw.SeparateDeduction

namespace TaxLaw.Personal
open TaxCode.Individual Lean

/-! Fields are mutually exclusive with adjustments already reflected in the
    base return. Dollar units. The optional events are explicit elections or
    transactions. Null asserts absence within the documented scenario. -/
inductive ChildPolicy where
  | requireAgreement | schedule8812 | upstreamReading
  deriving ToJson, FromJson, Repr, DecidableEq

structure Elections where
  childPolicy : ChildPolicy := .requireAgreement
  headEmploymentSSN : Bool := true
  spouseEmploymentSSN : Bool := true
  earnerEmploymentSSN : Bool := true
  vinOnReturn : Bool := true
  mfsApartAllYear : Bool := false
  /-- Omit only when no age or blindness addition for the other MFS spouse is claimed. -/
  separateSpouse? : Option Definitions.SeparateSpouse := none
  qbiWages : Nat := 0
  qbiUnadjustedPropertyBasis : Nat := 0
  specifiedServiceBusiness : Bool := false
  deriving ToJson, FromJson, Repr

structure Credits where
  family? : Option FilingCredit.Details := none
  headStudent : Bool := false
  spouseStudent : Bool := false
  spouseSavings : Nat := 0
  headSaverDistributions : Nat := 0
  spouseSaverDistributions : Nat := 0
  ineligibleForEIC : Bool := false
  otherDisqualifyingInvestment : Nat := 0
  lifeLearningExpenses : Nat := 0
  limitedAOTCRefund : Bool := false
  excludedDependentCare : Nat := 0
  premiumAdvances : Nat := 0
  priorAMTAvailable8801Line21 : Nat := 0
  deriving Repr, ToJson, FromJson

structure Classes where
  /-- 28% rate gain worksheet lines 1, 3–5 combined. 2 and 6 computed here. -/
  collectiblesLessLongLossCarry : Int := 0
  /-- Already determined unrecaptured §1250 gain after worksheet offsets. -/
  unrecaptured : Nat := 0
  deriving Repr, ToJson, FromJson, DecidableEq

structure Input where
  base : California.Case
  selfEmployment? : Option SE.Work := none
  localTaxes? : Option SALT.Ledger := none
  prior2024? : Option History.Prior := none
  lumpSum? : Option Benefits.Election := none
  casualties? : Option Casualty.Facts := none
  tableContext : TableUse.Context := {}
  educators : Option Educator.Pair := none
  elections : Elections := {}
  credits : Credits := {}
  kin : Option Kin.HouseholdFacts := none
  classes : Classes := {}
  alternativeClasses : Classes := {}
  /-- Differences in basis or losses from other investments. Excludes this ISO. -/
  otherFederalAMTGains : Capital.Gains := {}
  /-- Noncapital adjustments on Form 6251 excluding lines 1, 2a, 2h, 2i, 2k
      and any tax refund already entered via localTaxes. -/
  otherFederalAMTI : Int := 0
  /-- Form 8960, other income and allowable deductions net of one another.
      Any passive income here must already be on the base return. -/
  otherInvestmentNet : Int := 0
  investment : Option Investment.Ledger := none
  wageBases : Option Wages.Earners := none
  stockGift : Option Giving.Shares := none
  donations? : Option Charity.Ledger := none
  businessDeduction? : Option QBI.Account := none
  hsa : Option HSA.Account := none
  alimony : Option Alimony.Support := none
  option : Option ISO.Exercise := none
  optionSource : Option OptionSource.Facts := none
  smallStock : Option QSBS.Stock := none
  rollover? : Option Roll.Sale := none
  trade : Option Trade.Lot := none
  mortgage : Option Mortgage.Debtor := none
  homeLoan? : Option Interest.HomeLoan := none
  investmentLoan? : Option Interest.Broker := none
  withdrawal : Option Early.Withdrawal := none
  pension? : Option Pension.Transaction := none
  foreignHead : Option Foreign.Worker := none
  foreignSpouse : Option Foreign.Worker := none
  foreignCredit : Foreign.Credit := .none
  child : Option Family.Child := none
  parent : List Family.InterestOnly := []
  deriving Repr, ToJson, FromJson

def agiSteps (x : Input) (h : Household) :=
  Benefits.steps h x.elections.mfsApartAllYear x.lumpSum?

def has2555 (x : Input) := x.foreignHead.isSome || x.foreignSpouse.isSome

structure Events where
  option : ISO.Effects
  stock : QSBS.Split
  mortgage : Option Mortgage.Interest
  early : Option Early.Tax
  excludedWages : Nat
  amounts : Capital.SalesTotal
  stateAmounts : Capital.SalesTotal
  disposition2k : Int
  dispositionCalifornia : Int
  parentTax : Nat
  hsa : Option HSA.Effects
  gift : Option Giving.Both
  kin : Option (List Kin.Qualifications)
  trade : Option Trade.Result
  caOptionSource : Option OptionSource.Contribution
  alimony : Option Alimony.Both
  casualties? : Option Casualty.Both
  selfEmployment? : Option SE.Earnings
  localTaxes? : Option SALT.Split
  rollover? : Option Roll.Result
  homeLoan? : Option Interest.LoanReport
  investmentLoan? : Option (Interest.Sides Interest.Limitation)
  donations? : Option Charity.ReturnYear
  pension? : Option Pension.Result
  deriving ToJson, Repr

structure Prepared where
  h : Household
  state : California.Facts
  events : Events
  opening : Option History.Opening

def Prepared.stateHousehold (p : Prepared) :=
  {p.h with stateLocalTaxes := p.h.stateLocalTaxes + (p.events.localTaxes?.map SALT.Split.foreignReal).getD 0}

/-- Schedule CA Part II, line 4 column C. The limitation worksheet and
    Schedule P line 2 both use federal Schedule A, line 4. -/
def hsaMedicalDifference (federalExpenses agi : Int) (eligibleStateExpenses : Nat) : Int :=
  let excess := federalExpenses - California.portion (California.pos agi) 750
  California.pos (excess + eligibleStateExpenses) - California.pos excess

/-- Both schedules are prepared even if the taxpayer elects the standard
    deduction. Their adjustments are only used on the itemizing path. -/
def addInterest (x : Input) (p : Prepared) : Except String Prepared := do
  let h := p.h
  let items := p.state.items
  if (x.homeLoan?.isSome || x.investmentLoan?.isSome) &&
      (p.state.residence.source?.isSome || x.child.isSome || x.otherFederalAMTI != 0) then
    throw "Debt allocations require a resident adult without duplicate Form 6251 entries"
  if x.homeLoan?.isSome && (x.mortgage.isSome || h.mortgageInterest != 0 ||
      items.mortgageDifference != 0 || items.mortgageAMTAddback != 0) then
    throw "Supply the home loan or prepared interest, never both"
  let home ← x.homeLoan?.mapM (Interest.calculateLoan (h.filing == .mfs))
  if let some k := x.investmentLoan? then
    let a := p.state.adjustments
    if x.investment.isSome || x.otherInvestmentNet != 0 || !x.parent.isEmpty || has2555 x ||
        x.classes != {} || x.alternativeClasses != {} || x.smallStock.isSome ||
        h.taxExemptInterest != 0 || h.qbi != 0 || h.seIncome != 0 ||
        a.treasuryInterest + a.otherStateMunicipalInterest + a.excluded1202Gain +
          a.otherAdditions + a.otherSubtractions != 0 ||
        p.events.amounts.regular != p.events.amounts.alternative ||
        p.events.stateAmounts.regular != p.events.amounts.regular ||
        p.events.stateAmounts.alternative != p.events.amounts.regular ||
        items.otherBeforeLimit != 0 || items.otherProtectedFederal != 0 ||
        items.investmentAMTDifference != 0 || p.state.preferences.otherAdjustments != 0 then
      throw "Review competing investment ledgers, special gains, income or AMT bases"
    if (k.electedUS > 0 && x.base.federalItemize != some true) ||
        (k.electedCA > 0 && x.base.californiaItemize != some true) then
      throw "An investment income election requires explicit itemization in that jurisdiction"
  let margin ← x.investmentLoan?.mapM (fun m => Interest.broker m h)
  let items := (margin.map (Interest.stateItems items)).getD items
  let items := (home.map (fun t => {items with
    mortgageDifference := (t.california.regular:Int)-t.federal.regular,
    mortgageAMTAddback := t.california.difference.toNat})).getD items
  return {p with
    h := (home.map (fun t => {h with mortgageInterest := (t.federal.regular:Int)})).getD h,
    state := {p.state with items},
    events := {p.events with homeLoan? := home, investmentLoan? := margin}}

def availableCredits (x : Input) (h : Household) : Except String Unit := do
  if x.credits.spouseSavings > h.retirementContributions ||
      (h.spouse.isNone && (x.credits.spouseSavings > 0 || x.foreignSpouse.isSome)) then
    throw "Check spouse and allocation of retirement contributions"
  if !Foreign.creditable x.foreignCredit h.filing (has2555 x) then
    throw "Check 904(j) qualifications or separate 1116 regular and AMT baskets"
  if let .forms1116 _ _ := x.foreignCredit then
    if x.base.federalItemize.isNone then
      throw "Specify the federal deduction election for which 1116 denominators were prepared"
  if x.credits.premiumAdvances > 0 && (h.marketplacePremium = 0 || h.benchmarkPremium = 0) then
    throw "Reconciliation requires coverage premiums"

def checkedChild (x : Input) (h : Household) (c : California.Facts) : Except String (Option Nat) := do
  match x.child, c.child with
  | none, none => return c.preferences.limitedChildEarnings
  | some r, some state =>
    if !Family.subject r h || state.unearned ≤ 2700 || h.qualifiedDividends > 0 ||
        h.longTermGains > 0 || has2555 x || x.option.isSome || x.smallStock.isSome || x.trade.isSome ||
        !x.parent.isEmpty || x.otherFederalAMTGains != {} then
      throw "Requires ordinary-income 8615 and FTB 3800 in both jurisdictions"
    if r.us.parentTaxWithout3803 != C.line16Tax r.us.parentFiling r.us.parentTaxable ||
       state.parentTaxWithout3803 != California.regularTax state.parentFiling state.parentTaxable then
      throw "Parent return must have ordinary table/schedule tax without special rates"
    return some r.earned
  | _, _ => throw "Supply both 8615 and 3800 or resolve one-jurisdiction child tax separately"

def addStock (base : Capital.Gains) (long : Bool) (gain : Nat) : Capital.Gains :=
  if long then {base with long := base.long + gain} else {base with short := base.short + gain}

def stateGainDifference (f : Filing) (us ca : Capital.Gains) := ca.taxed f - us.taxed f

theorem state_netting (f : Filing) (us ca : Capital.Gains) :
    us.taxed f + stateGainDifference f us ca = ca.taxed f := by
  unfold stateGainDifference; omega

theorem signed_capital (f : Filing) (u c : Capital.Gains) :
    let delta := stateGainDifference f u c
    u.taxed f + delta.toNat - (-delta).toNat = c.taxed f := by
  unfold stateGainDifference; omega

def amounts (h : Household) (long : Bool) (stock : QSBS.Split)
    (sales : List ISO.Disposed) (other : Capital.Gains) : Capital.SalesTotal × Capital.SalesTotal :=
  let base := Capital.Gains.mk h.shortTermGains h.longTermGains
  let us := Capital.total (addStock base long (stock.other + stock.rate28)) sales
  let ca := Capital.total (addStock base long stock.stateGain) sales
  let alt := Capital.Gains.mk (us.alternative.short + other.short) (us.alternative.long + other.long)
  ({us with alternative := alt}, ca)

/-- Adding the same trades to both books preserves the ordering of the
    two capital-income totals even for a mix of gains and losses. -/
private theorem fold_order (ds : List ISO.Disposed) (a b : Capital.SalesTotal)
    (h : a.regular.short + a.regular.long ≤ b.regular.short + b.regular.long) :
    let x := ds.foldl Capital.accumulate a
    let y := ds.foldl Capital.accumulate b
    x.regular.short + x.regular.long ≤ y.regular.short + y.regular.long := by
  induction ds generalizing a b with
  | nil => exact h
  | cons d ds ih =>
    simp only [List.foldl_cons]
    apply ih
    simp only [Capital.accumulate]; split <;> dsimp only <;> omega

/-- §18152. The addback used below is a Nat even though each capital
    subtotal is signed. A loss cap can make it smaller than the raw
    federal §1202 exclusion. Verify the actual conversion and netting. -/
theorem qsbs_bridge (h : Household) (long old : Bool) (gain cap : Nat) (t : QSBS.Tier)
    (ds : List ISO.Disposed) (alt : Capital.Gains) :
    let books := amounts h long (QSBS.split gain cap t old) ds alt
    let us := books.1.regular
    let ca := books.2.regular
    us.taxed h.filing + (stateGainDifference h.filing us ca).toNat = ca.taxed h.filing := by
  let s := QSBS.split gain cap t old
  let r := amounts h long s ds alt
  have balance := (QSBS.balance gain cap t old).1
  change s.excluded + s.rate28 + s.other = s.stateGain at balance
  have order : r.1.regular.short + r.1.regular.long ≤ r.2.regular.short + r.2.regular.long := by
    simp only [r, amounts, Capital.total]
    apply fold_order
    simp only [addStock]; split <;> dsimp only <;> omega
  change r.1.regular.taxed h.filing + (stateGainDifference h.filing r.1.regular r.2.regular).toNat =
    r.2.regular.taxed h.filing
  unfold stateGainDifference Capital.Gains.taxed
  omega

theorem hsa_deduction_removed (h : Household) (a : California.Adjustments) (agi ss : Int) (n : Nat) :
    California.stateAGI {h with hsaContributions := n} a (agi-n) ss =
      California.stateAGI {h with hsaContributions := 0} a agi ss := by
  unfold California.stateAGI A.hsaDeduction A.educatorDeduction
  dsimp only; omega

theorem unemployment_removed (h : Household) (a : California.Adjustments) (agi ss k : Int) :
    California.stateAGI {h with unemployment := h.unemployment + k} a (agi+k) ss =
      California.stateAGI h a agi ss := by
  unfold California.stateAGI A.hsaDeduction A.educatorDeduction
  dsimp only; omega

def supportAdjustment (a : California.Adjustments) (d : Int) :=
  {a with otherAdditions := a.otherAdditions + d.toNat,
          otherSubtractions := a.otherSubtractions + (-d).toNat}

theorem support_balance (h : Household) (a : California.Adjustments) (agi ss us ca : Int) :
    California.stateAGI h (supportAdjustment a (ca-us)) (agi+us) ss =
      California.stateAGI h a agi ss + ca := by
  unfold California.stateAGI supportAdjustment
  dsimp only; omega

-- Optional delta relative to the US regular base before carryovers.
-- The two offsets are independent when California AMT basis differs.
def prepareBook (x : Input) (stateSale : Option (Capital.Gains × Capital.Gains)) :
    Except String Prepared := do
  TableUse.validate x.tableContext
  let r := x.base
  California.checkScope r.year r.unresolved
  let (h,c,kin) ← match x.kin with
    | none => pure (r.household, r.california, none)
    | some k => do
      let (h,c,checked) ← Kin.verified k r.household r.california
      pure (h,c,some checked)
  California.checkHousehold h
  if c.residence.source?.isSome && c.claims.rent != .noClaim then
    throw "540NR renters need their full resident month count. Use the tenantReturn case."
  let h ← Educator.enter h x.educators
  availableCredits x h
  if let some facts := x.credits.family? then
    FilingCredit.validate facts h.filing x.elections.headEmploymentSSN
      x.elections.spouseEmploymentSSN r.california.claims.earned.isSome
  let claim := FilingCredit.stateClaim (has2555 x) x.credits.family? c.claims.earned
  let c := {c with claims := {c.claims with earned := claim}}
  let taxes ← x.localTaxes?.mapM (SALT.validate h c)
  let refund := (taxes.map SALT.Split.refundInIncome).getD 0
  if refund != 0 && (h.otherIncome != 0 || c.adjustments.otherSubtractions != 0 ||
        x.otherFederalAMTI != 0 || x.child.isSome) then
    throw "Enter the taxable SALT refund, state subtraction and 6251 reversal once. Child return needs review."
  if h.qualifiedTips > 0 && h.seIncome != 0 && x.businessDeduction?.isNone then
    throw "Identify employee vs self-employed tips and exclude the section 224 business amount from QBI. Use the sole-trader tip worksheet or a reconciled business ledger."
  let work ← x.selfEmployment?.mapM (SE.prepare h c x.wageBases)
  Wages.validate (if work.isSome then {h with seIncome := 0} else h) x.wageBases
  if work.isNone && h.filing == .mfj && h.seIncome != 0 then
    throw "Identify the operator and both W-2 bases in selfEmployment on a joint return"
  if h.filing == .mfs && (r.federalItemize.isNone || r.californiaItemize.isNone) then
    throw "Resolve coordinated separate-return elections"
  Definitions.validateSeparate h.filing r.federalItemize x.elections.separateSpouse?
  if c.residence.source?.isSome && (x.smallStock.isSome || x.trade.isSome ||
      x.withdrawal.isSome || has2555 x || x.child.isSome || x.stockGift.isSome || x.hsa.isSome || x.alimony.isSome || !x.parent.isEmpty) then
    throw "New income events require full-year resident with identical service sourcing"
  if x.optionSource.isSome && (h.shortTermGains != 0 || h.longTermGains != 0 || h.socialSecurity != 0 ||
      h.iraContributions != 0 || h.studentLoanInterest != 0 || c.claims.earned.isSome) then
    throw "540NR ISO requires independent source amounts and no competing gain, AGI adjustment or 3514"
  if c.preferences.isoAdjustment != 0 || c.adjustments.excluded1202Gain != 0 ||
      !c.parent3803.isEmpty || c.early.retirement + c.early.simpleFirstTwoYears +
        c.early.education + c.early.msa > 0 then
    throw "Enter transactions once. Remove prepared ISO, 1202, early or 3803 adjustments."
  if !x.parent.all Family.electable then throw "Invalid 8814 or FTB 3803 interest election"
  if let some s := x.stockGift then
    if c.items.charityDifference != 0 || x.child.isSome then throw "Review stock gift with other adjustments"
    Giving.validate s
  if x.hsa.isSome && (h.hsaContributions != 0 || c.adjustments.employerHSA != 0 ||
      c.items.medicalDifference != 0 || x.child.isSome || has2555 x) then
    throw "Indicate HSA contributions, income and medical differences only once"
  if x.alimony.isSome && (h.iraContributions != 0 || h.studentLoanInterest != 0 ||
      h.otherIncome != 0 || c.adjustments.otherAdditions != 0 || c.adjustments.otherSubtractions != 0 ||
      x.child.isSome || has2555 x) then
    throw "Review other income, IRA or separate MAGI limits. Do not also enter support adjustments."
  let support ← x.alimony.mapM (fun a => Alimony.calculate a (h.filing == .mfj))
  let hsa ← x.hsa.mapM (HSA.calculate h)
  let unqualified := (hsa.map HSA.Effects.includedDistributions).getD 0
  let limited ← checkedChild x h c
  let feieHead ← Foreign.exclusion x.foreignHead (A.headWages h)
  let feieSpouse ← Foreign.exclusion x.foreignSpouse h.wagesSpouse
  let e := feieHead + feieSpouse
  if has2555 x && (h.seIncome != 0 || h.canBeClaimedAsDependent || c.spouseDependent ||
      x.classes != {} || x.alternativeClasses != {} || x.option.isSome || x.smallStock.isSome || x.trade.isSome ||
      h.iraContributions != 0 || h.childCareExpenses != 0 || !x.parent.isEmpty) then
    throw "Review housing, excluded compensation, Form 2555 allocations or special capital gain"
  let opt ← match x.option with
    | none => pure ({} : ISO.Effects)
    | some lot => ISO.calculate lot
  let (residence, source) ← OptionSource.includeSource c x.option opt x.optionSource
  if x.rollover?.isSome && (residence.source?.isSome || x.child.isSome || has2555 x ||
      x.smallStock.isSome || x.trade.isSome || h.shortTermGains != 0 || h.longTermGains != 0 ||
      x.otherFederalAMTGains != {} || c.adjustments.otherAdditions != 0) then
    throw "Enter one 1045 disposition with matching initial state and AMT basis, no 1202 exclusion or prepared capital adjustments"
  let rolled ← x.rollover?.mapM Roll.calculate
  let stock ← match x.smallStock with
    | none => pure ({} : QSBS.Split)
    | some s => QSBS.calculate (h.filing == .mfs) s
  let long := x.smallStock.any (fun s => s.sold.stamp > s.issued.stamp + 10000)
  let trade ← x.trade.mapM Trade.calculate
  let (u0,c0) := amounts h long stock opt.sales x.otherFederalAMTGains
  let us0 := Roll.enter (Trade.includeTrade u0 trade false) rolled false
  let ca0 := Roll.enter (Trade.includeTrade c0 trade true) rolled true
  let ca0 := match stateSale with
    | none => ca0
    | some (r,a) =>
      {ca0 with regular := ⟨ca0.regular.short+r.short,ca0.regular.long+r.long⟩,
                alternative := ⟨ca0.alternative.short+a.short,ca0.alternative.long+a.long⟩}
  let prior ← x.prior2024?.mapM (History.checkPrior h.filing)
  if prior.isSome && (residence.source?.isSome || x.child.isSome ||
      x.classes != {} || x.alternativeClasses != {} || c.otherTax34 > 0) then
    throw "2024 history requires resident Form 540 and separate review of child, G-1, 28% and 1250 worksheets"
  let (us,ca) := (prior.map (fun r => History.apply r.losses us0 ca0)).getD (us0,ca0)
  let credits := prior.bind History.Opening.credits
  if credits.isSome && (x.credits.priorAMTAvailable8801Line21 ≠ 0 || c.claims.priorAMT ≠ 0) then
    throw "Remove entered minimum tax credit balances when reconstructing Forms 8801 and 3510"
  let stateCredit := (credits.map (·.california.available)).getD c.claims.priorAMT
  if us.compensation ≠ 0 && h.seIncome ≠ 0 then
    throw "Reconcile ISO wages with the self-employment payroll base"
  if x.pension?.isSome && (x.withdrawal.isSome || c.residence.source?.isSome ||
      x.child.isSome || has2555 x || c.adjustments.otherAdditions != 0 ||
      c.adjustments.otherSubtractions != 0) then
    throw "Supply one resident retirement transaction without other adjustments or early withdrawals"
  let pension ← x.pension?.mapM (Pension.event h)
  let distribution := pension.getD {}
  let early ← x.withdrawal.mapM (Early.calculate h)
  if x.mortgage.isSome && (c.items.mortgageDifference != 0 || c.items.mortgageAMTAddback != 0) then
    throw "Supply mortgage adjustments or qualified acquisition loans once"
  let interest ← x.mortgage.mapM (fun z => Mortgage.calculate z (h.filing == .mfs) h.mortgageInterest.toNat)
  let us2k := Capital.adjustment h.filing us
  let ca2k := Capital.adjustment h.filing ca
  let delta := stateGainDifference h.filing us.regular ca.regular
  let adj := {c.adjustments with
    otherAdditions := c.adjustments.otherAdditions + delta.toNat + e + distribution.caTaxable529 +
      (hsa.map HSA.Effects.stateEarningsAndEmployer).getD 0,
    otherSubtractions := c.adjustments.otherSubtractions + refund + (-delta).toNat + distribution.recoveredCAExtra +
      (early.map Early.Tax.caExcludedBasis).getD 0 + unqualified}
  let mortgageDiff := interest.map (fun m => (m.california : Int) - m.federal)
  let state := {c with
    residence, claims := {c.claims with priorAMT := stateCredit},
    adjustments := supportAdjustment adj ((support.map Alimony.Both.stateDifference).getD 0),
    early := (early.map Early.Tax.stateEarly).getD {education := distribution.caTaxable529},
    items := {c.items with
      propertyPaid := (taxes.map SALT.Split.stateBeforeLimit).getD c.items.propertyPaid,
      mortgageDifference := mortgageDiff.getD c.items.mortgageDifference},
    parent3803 := x.parent.map Family.InterestOnly.taxableInterest,
    preferences := {c.preferences with
      limitedChildEarnings := limited, isoAdjustment := opt.exerciseAddition,
      otherAdjustments := c.preferences.otherAdjustments + ca2k} }
  let p := {h with
    wages := h.wages + us.compensation,
    pensions := h.pensions + distribution.federalPension,
    hsaContributions := h.hsaContributions + (hsa.map HSA.Effects.deduction).getD 0,
    -- Signed §71/215 contribution to AGI. Events keep gross and deduction separate.
    stateLocalTaxes := (taxes.map (fun p => (p.federalBeforeCap : Int))).getD h.stateLocalTaxes,
    otherIncome := h.otherIncome + refund + unqualified + (support.map (·.federal.change)).getD 0,
    taxableInterest := h.taxableInterest + (x.parent.map Family.income).sum,
    shortTermGains := us.regular.short, longTermGains := us.regular.long,
    mortgageInterest := (interest.map (fun m => (m.federal : Int))).getD h.mortgageInterest }
  let p := (work.map (SE.incomeProjection p)).getD p
  let state := (work.map (SE.state state)).getD state
  if let some election := x.lumpSum? then
    if !Benefits.valid election p || has2555 x || x.child.isSome || !x.parent.isEmpty then
      throw "Review section 86 years, records, benefits, allocations, IRA and modified AGI"
  let agi := (agiSteps x (withScheduleCQbi p)).agi - e
  if let some a := x.businessDeduction? then
    if !QBI.agrees h a || x.elections.qbiWages+x.elections.qbiUnadjustedPropertyBasis != 0 ||
        x.elections.specifiedServiceBusiness || x.child.isSome || has2555 x then
      throw "Review QBI columns, eligibility, amounts already on the return and duplicate single-business elections"
  let gift := x.stockGift.map fun lot => Giving.compute agi p.charitableCash lot
  if x.donations?.isSome && (x.stockGift.isSome || p.charitableCash != 0 ||
      c.items.charityDifference != 0 || x.child.isSome || residence.source?.isSome ||
      p.filing == .mfs || has2555 x || agi < 0) then
    throw "Use one reviewed resident donation ledger without overlapping claims, carrybacks or allocation"
  let donations ← x.donations?.mapM (Charity.calculate agi.toNat)
  if x.casualties?.isSome && (residence.source?.isSome || x.child.isSome || has2555 x || agi < 0 ||
      c.items.otherBeforeLimit != 0 || c.items.otherProtectedFederal != 0 ||
      h.filing == .mfs) then
    throw "Personal casualty adjustment requires a full-year resident, no competing source, spouse allocation or duplicate itemized loss"
  let losses ← x.casualties?.mapM (fun l => Casualty.check l agi.toNat)
  -- Schedule CA Part II worksheet, line 2, uses federal
  -- Schedule A line 15. Qualified net disaster loss goes on line 16.
  let state := {state with items := {state.items with
    medicalDifference := state.items.medicalDifference +
      (hsa.map (fun m => hsaMedicalDifference p.medicalExpenses agi m.stateMedical)).getD 0,
    otherBeforeLimit := state.items.otherBeforeLimit + (losses.map (·.california.additionalIfItemizing)).getD 0,
    otherProtectedFederal := state.items.otherProtectedFederal + (losses.map (·.federal.additionalIfItemizing)).getD 0,
    charityDifference := state.items.charityDifference + (gift.map (·.california.propertyUsed)).getD 0 +
      (donations.map (·.california.beforeItemization)).getD 0}}
  let events := Events.mk opt stock interest early e us ca us2k ca2k
    (x.parent.map Family.addition).sum hsa gift kin trade source support losses work taxes rolled none none donations pension
  if let some ledger := x.investment then Investment.validate ledger p x.otherInvestmentNet
  addInterest x ⟨p, state, events, prior⟩

def prepare (x : Input) := prepareBook x none

def deductions (x : Input) (e : Nat) (elect : Bool) : B.Facts :=
  let p := x.elections
  { electItemize := some elect, excludedIncome := e, qbiSstb := p.specifiedServiceBusiness,
    qbiW2Wages := p.qbiWages, qbiUbia := p.qbiUnadjustedPropertyBasis, headSsn := p.headEmploymentSSN,
    spouseSsn := p.spouseEmploymentSSN, earnerSsn := p.earnerEmploymentSSN, vinReported := p.vinOnReturn }

def schedule (h : Household) (ti : Int) (cls : Classes) (stock28 : Nat) (g : Capital.Gains) :
    TaxCode.Forms.ScheduleD.Inputs :=
  let gain28 := max 0 (cls.collectiblesLessLongLossCarry + stock28 + min 0 g.short)
  ⟨h.filing, ti, h.qualifiedDividends, g.ncg, gain28, cls.unrecaptured⟩

end TaxLaw.Personal
