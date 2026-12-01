import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalYieldTest

namespace TaxLaw.CheckFederalIssuerDiscount
open Lean StatutoryCheck

open CheckFederalYieldTest
open CheckFederalEnergyCosts (Money cash cents)

structure PersonalLoan where
  betweenNaturalPersons : Bool
  inBusinessOfLender : Bool
  principalTaxAvoidancePurpose : Bool
  amountAdvancedCents : Nat
  earlierOutstandingCents : Nat
  additionalSpousalLoansIncludingOnlySpousesNotApartAllYear : Nat
  deriving Repr, ToJson, FromJson

def excepted (l : PersonalLoan) :=
  l.betweenNaturalPersons && !l.inBusinessOfLender && !l.principalTaxAvoidancePurpose &&
    l.amountAdvancedCents+l.earlierOutstandingCents+
      l.additionalSpousalLoansIncludingOnlySpousesNotApartAllYear ≤ 1000000

-- Amounts before acquisition premium and without the holder de
-- minimis exclusion. Include authorized alternative timing for
-- issuer de minimis OID or short tax-exempt obligations as applicable.
structure Accrual where
  oidForPeriodCents : Nat
  periodDays : Nat
  daysInTaxYear : Nat
  deriving Repr, ToJson, FromJson

def daily (a : Accrual) :=
  cents a.oidForPeriodCents / cents a.periodDays * cents a.daysInTaxYear

def proRata (a : Accrual) :=
  cents a.daysInTaxYear * (cents a.oidForPeriodCents / cents a.periodDays)

theorem daily_portions (a : Accrual) : daily a = proRata a := Rat.mul_comm _ _

structure Holder where
  usPerson : Bool
  related267b : Bool
  eciWithoutTreatyExemptionOrReductionCents : Nat
  cfc957OrPfic1297 : Bool
  explicitRegulatoryExemptionFromB : Bool
  includedByUS958aOwnersBeforeExpensesOrQualifiedDeficits : Nat
  deriving Repr, ToJson, FromJson

def early (q : Holder) (rest : Rat) :=
  if q.usPerson || !q.related267b then rest
  else if q.cfc957OrPfic1297 && !q.explicitRegulatoryExemptionFromB then
    min rest (cents q.includedByUS958aOwnersBeforeExpensesOrQualifiedDeficits)
  else min rest (cents q.eciWithoutTreatyExemptionOrReductionCents)

def foreignCap (q : Holder) (rest : Rat) :=
  if q.related267b ∧ q.usPerson = false then
    let ceiling := if q.cfc957OrPfic1297 = false ∨ q.explicitRegulatoryExemptionFromB
      then q.eciWithoutTreatyExemptionOrReductionCents
      else q.includedByUS958aOwnersBeforeExpensesOrQualifiedDeficits
    min (cents ceiling) rest
  else rest

theorem related_foreign_timing (q : Holder) (v : Rat) : early q v = foreignCap q v := by
  unfold early foreignCap
  grind

structure Facts where
  instrument1275a1 : Bool
  issuerPrimarilyLiable : Bool
  natural : PersonalLoan
  instrument : Instrument
  holder : Holder
  cashMethod : Bool
  personalUse1275bAtIncurrence : Bool
  yearAccruals : List Accrual
  deferredFromBeforeCents : Nat
  undeductedForEarningsFromBefore : Nat
  eligibleCashOrOtherPropertySettledThisYearCents : Nat
  -- Ratios attribute the lifetime disqualification to the actual
  -- 2025 issuer accrual and to §1272(a) inclusions of a corporate
  -- holder. For homogeneous OID they are annual OID / lifetime OID.
  lifetimeDisqualificationAttributedToIssuer : Nat × Nat
  attributedToHolder1272Inclusion : Nat × Nat
  corporateHolder : Bool
  asIfDividendWithoutEarningsReductionForDeniedOID : Nat
  deriving Repr, ToJson, FromJson

def shortOrPersonal (q : Facts) :=
  let y := q.instrument.terms
  q.cashMethod && (q.personalUse1275bAtIncurrence || y.matures.stamp ≤ y.issued.stamp+10000)

def total (q : Facts) := (q.yearAccruals.map daily).sum

def validRatio (p : Nat × Nat) := p.2 > 0 && p.1 ≤ p.2
def byShare (x : Rat) (p : Nat × Nat) := x*(cents p.1 / cents p.2)

def lifetime (y : Yield) := cents (barredNumerator y) / cents y.ytm

def validTerms (y : Yield) :=
  y.issued.valid && y.matures.valid && y.issued.stamp ≤ y.matures.stamp &&
    y.unitsPerPercentagePoint > 0 && y.fullDiscountCents ≤ y.totalReturnIncludingCouponsCents &&
    y.periods.all (fun p => p.close.valid && p.close.stamp ≤ y.matures.stamp) &&
    y.payments.all (fun p => p.latest.valid && p.deferredIssuerDebtOrSharesUntil.all California.Date.valid)

def ready (q : Facts) :=
  let t := q.instrument
  validTerms t.terms &&
  q.yearAccruals.all (fun a => a.periodDays > 0 && a.daysInTaxYear ≤ a.periodDays) &&
  (!(candidateDebt t && high t.terms) || !(t.predecessor.any (needsPrice t.terms))) &&
  (!restricted t || barredNumerator t.terms == 0 ||
    (validRatio q.lifetimeDisqualificationAttributedToIssuer &&
     (!q.corporateHolder || validRatio q.attributedToHolder1272Inclusion) &&
      byShare (lifetime t.terms) q.lifetimeDisqualificationAttributedToIssuer ≤ total q))

structure Amount where
  section163e5Applies : Bool
  lifetimeDenied : Money
  permanentlyDeniedThisYear : Money
  timingAllowsNow : Money
  deferred : Money
  dividendFor243245246246A : Money
  timingWithoutHighYieldRuleForEarnings : Money
  deriving Repr, DecidableEq, ToJson

def timing (q : Facts) (delay : Bool) (v : Rat) :=
  let settled := min v (cents q.eligibleCashOrOtherPropertySettledThisYearCents)
  let release := if delay || shortOrPersonal q then 0 else early q.holder (v-settled)
  settled+release

def permitted (q : Facts) (delay : Bool) (pool : Rat) :=
  let unpaid := max 0 (pool - cents q.eligibleCashOrOtherPropertySettledThisYearCents)
  if delay ∨ shortOrPersonal q then pool-unpaid
  else pool-(unpaid-foreignCap q.holder unpaid)

theorem only_after_payment (q : Facts) (d : Bool) (v : Rat) : timing q d v = permitted q d v := by
  simp only [timing,permitted,related_foreign_timing]
  grind

def accounting (q : Facts) (today : Rat) (restrictedByYield : Bool)
    (applyTiming : Facts → Bool → Rat → Rat) : Amount :=
  let full := if restrictedByYield then lifetime q.instrument.terms else 0
  let denied := byShare full q.lifetimeDisqualificationAttributedToIssuer
  let eligible := today - denied + cents q.deferredFromBeforeCents
  let deduct := applyTiming q restrictedByYield eligible
  let dividend :=
    if q.corporateHolder then min (byShare full q.attributedToHolder1272Inclusion)
        (cents q.asIfDividendWithoutEarningsReductionForDeniedOID)
    else 0
  ⟨restrictedByYield,cash full,cash denied,cash deduct,cash (eligible-deduct),cash dividend,
    cash (applyTiming q false (today + cents q.undeductedForEarningsFromBefore))⟩

def issue := "核对 OID 每期及当年天数、发行价、收益和 2010 换债重算，核实终身禁扣部分归属于本期的比例"
def applicable (x : Facts) := x.instrument1275a1 && x.issuerPrimarilyLiable && !(excepted x.natural)

def run (x : Facts) : Outcome Amount :=
  if !applicable x then .outside else if !(ready x) then .needs issue
  else .ordinary (accounting x (total x) (restricted x.instrument) timing)

def law (x : Facts) (y : Outcome Amount) : Prop :=
  (applicable x = false ∧ y = .outside) ∨
  (applicable x ∧ ready x = false ∧ y = .needs issue) ∨
  (applicable x ∧ ready x ∧ ∃ corp : Bool, (corp ↔ highDebt x.instrument) ∧
    y = .ordinary (accounting x (x.yearAccruals.map proRata).sum corp permitted))

theorem agrees (x : Facts) (y : Outcome Amount) : run x = y ↔ law x y := by
  have h : timing = permitted := funext fun a => funext fun b => funext (only_after_payment a b)
  have r := debt_during_c_period x.instrument
  simp only [law,run,total,funext daily_portions,h,← r]
  cases applicable x <;> cases ready x <;> simp <;> exact eq_comm

def discount : Facts :=
  ⟨true,true,⟨false,false,false,0,0,0⟩,⟨.cCorp,exampleYield,none,false,false⟩,
    ⟨true,false,0,false,false,0⟩,false,false,[⟨150000,360,180⟩],0,0,25000,(1,10),(1,10),true,10000⟩

theorem dividend_and_issuer :
    run discount = .ordinary ⟨true,⟨150000,1⟩,⟨15000,1⟩,⟨25000,1⟩,
        ⟨35000,1⟩,⟨10000,1⟩,⟨75000,1⟩⟩ ∧
    run {discount with instrument := {discount.instrument with debtor := .sCorpPeriod}} =
      .ordinary ⟨false,⟨0,1⟩,⟨0,1⟩,⟨75000,1⟩,⟨0,1⟩,⟨0,1⟩,⟨75000,1⟩⟩ ∧
    early ⟨false,true,900,false,false,500⟩ 1000 = 900 ∧
    early ⟨false,true,900,true,false,500⟩ 1000 = 500 ∧
    excepted ⟨true,false,false,950000,50000,0⟩ ∧
    excepted ⟨true,false,false,950000,50000,1⟩ = false := by decide +kernel

end TaxLaw.CheckFederalIssuerDiscount
