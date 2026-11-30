import TaxLaw.TaxCharacterAndLimits
import TaxLaw.SecuredIncomeYear

namespace TaxLaw.RealtyCollectionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def saleAllocationRows (q : DeductibleLevy) : List (List Entry) :=
  let x := q.levy
  let t := q.schedules.domesticTransfer.getD (RealLaw.irsClosing false)
  let sale := q.schedules.domesticTransfer.isSome && RealLaw.uniformYear t
  let denominator := SALT.days t
  let attributable := SALT.numerator t
  let otherPays := t.isSeller != t.sellerLiableOrHeldWhenLienIfNeither
  let substitute := sale && !q.usesAccrualOnSale && otherPays
  let accrue := sale && q.usesAccrualOnSale && !q.accrual461cElection
  let otherwiseLost := SALT.deemedAccrual attributable q.usesAccrualOnSale
     q.accrual461cElection (q.neverDeductibleUnderMethod*denominator)
  let company := q.other.companyPaidTaxOnShareholderInterest
  let shifts := company > 0 && !q.other.shareholderReimbursed
  let se := x.individual && q.other.selfEmploymentTax > 0 && q.other.additional1401b2 ≤ q.other.selfEmploymentTax
  [[requires true "Apply the following exclusions before computing the deduction."],
   [dollars x.benefitsIncreasePropertyValue (afterDisallowances x)],
   [fraction sale (denominator*t.annual-attributable) denominator],
   [atDate sale t.sale,pending (q.schedules.domesticTransfer.isSome && !sale)
      "Check the property's tax period and actual sale and payment dates."],
   [fraction sale (SALT.sellerPart t) denominator],[fraction sale (SALT.buyerPart t) denominator],
   [requires substitute "Apply the cash-method sale-day rule."],
   [requires (sale && !q.usesAccrualOnSale) "The accounting method requires payment."],
   [requires (sale && otherPays) "The other party bears legal liability, using the lien-date owner if neither is liable."],
   [atDate substitute t.sale,fraction substitute attributable denominator],
   [requires accrue "Accrual method with no §461(c) election."],
   [fraction accrue attributable denominator],[fraction accrue otherwiseLost denominator],
   [atDate (accrue && otherwiseLost>0) t.sale],
   [subjectTo (company>0) q.other.shareholderReimbursed "Shift the otherwise allowable shareholder-interest tax."],
   [dollars shifts company],[dollars shifts 0],
   [fraction se (q.other.selfEmploymentTax-q.other.additional1401b2) 2],
   [requires se "Attribute to a nonemployee trade or business."],
   [dollars true (SALT.denied x.dollars x.disallowance)],
   [requires (x.authority == .qualifiedTribe7871) "Apply §7871 to the qualifying tribe or subdivision."]]

inductive PayrollCategory where
  | federalIncome | payroll3101 | railroad3201or3211 | withholding3402 | selfEmployment1401
  deriving Repr,ToJson,FromJson,DecidableEq

def payrollRestriction (code : SALT.Tax275) (kind : PayrollCategory) : SALT.Tax275 :=
  match code with
  | .federalIncomeIncludingPayroll n => .federalIncomeIncludingPayroll
      (if kind == .selfEmployment1401 then n else 0)
  | t => t

theorem withholding_is_not_self_employment (t paid : Nat) :
    SALT.denied paid (payrollRestriction (.federalIncomeIncludingPayroll t) .withholding3402) = paid := by
  simp [SALT.denied,payrollRestriction]

def disallowedRows (n : Nat) (tax : SALT.Tax275) (p : PayrollCategory) : List (List Entry) :=
  let code := payrollRestriction tax p
  let denied := SALT.denied n code
  let payroll := match code with | .federalIncomeIncludingPayroll _ => true | _ => false
  let chapter := match code with | .chapter _ => true | _ => false
  let deny := fun applies => [dollars applies denied]
  [deny true, deny payroll, deny (payroll && p == .payroll3101),deny (payroll && p == .railroad3201or3211),
   deny (payroll && p == .withholding3402),deny (code == .federalProfits),deny (code == .transferTaxes),
   deny (code == .foreignOrPossessionIncome true),deny (code == .realAllocatedToOther),
   deny chapter,[dollars (payroll && p == .selfEmployment1401) (n-denied)],
   [requires true "Separately test the exclusions in §164(c)."]]

inductive LevyQuestion where
  | deductTaxes (q : DeductibleLevy)
  | disallowTaxes (taxDollars : Nat) (category : SALT.Tax275) (payroll : PayrollCategory)
  | statePropertyTaxes (ledger : SALT.Ledger) (imposedUnder17935_17941_17948OrPart11 : Bool)
  deriving Repr,ToJson,FromJson

def levyPlan : LevyQuestion → Plan Effect
  | .deductTaxes q => ⟨"US:164",taxClasses q ++ salesElectionRows q ++ capRows q ++ saleAllocationRows q⟩
  | .disallowTaxes n ty p => ⟨"US:275",disallowedRows n ty p⟩
  | .statePropertyTaxes l prohibited =>
    ⟨"17220",
     [[requires true "Deny the §164(a)(3) deduction for state, local and foreign income, war profits and excess profits taxes."],
      [requires (electSales l.election) "Deny the federal optional general sales tax deduction."],
      [dollars l.verifiedCashPersonalAndOrdinaryDates (RealLaw.stateColumn l),
       requires true "Disapply §164(b)(6), including the foreign property exclusion, before the state itemized limitation."],
      [dollars prohibited 0,requires prohibited "Deny the enumerated California entity taxes in addition to §164(c)."] ]⟩

abbrev levyAllocationRule := readPlan levyPlan
theorem levyAllocation_cases (k : String) (q : LevyQuestion) (r : Judgments Effect) :
    resolve (levyAllocationRule k) q=some r ↔ permits (levyAllocationRule k) q r :=
  prescribed_effect _ _ _

def levySample : DeductibleLevy :=
  let motor : SALT.Purchase := ⟨.vehicle,true,true,3700,3100,true⟩
  let seller := RealLaw.irsClosing true
  ⟨⟨true,486,.statePossessionSubdivisionDC,.real,.outsideList,0,false,true,false,none⟩,
    ⟨true,25000,[],100,0,none,.tables 900 [motor],42000,275,some seller,500⟩,
    ⟨2025,.mfs,270000,0,0,0,46761⟩,motor,false,false,true,false,false,0,
    ⟨0,0,0,false,false,0,false,0,0⟩⟩

theorem two_jurisdictions_one_ledger :
    let q := levySample
    (SALT.split q.schedules).federalBeforeCap = 46761 ∧
    RealLaw.deduct5e ⟨q.limits.status,OptionalSales.modified q.limits,q.schedules⟩ = (17000,17000) ∧
    RealLaw.stateColumn q.schedules = 43261 := by decide +kernel
end TaxLaw.RealtyCollectionsLaw
