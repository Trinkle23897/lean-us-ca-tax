import TaxLaw.GeneralCreditAccounts
import TaxLaw.Return

namespace TaxLaw.BusinessCreditsLaw
open Lean
open ExpenseLaw (IncomeLimit)

/-- Start with gross federal expenses and a separately verified California
    tax base. All state adjustments, depreciation, CAMT income, FTC
    limits and the income effects of external credit lots are in x. -/
def corporationWithGBC (x : Corp.Corporation2025) (threshold : Threshold)
    (q : CreditSchedule) : Option (Corp.Both × BusinessLedger) := do
  guard (!Corp.beatSubject (Corp.largeReceipts x.us.group) x.us.erosion && x.us.retained.isNone)
  let credits ← verifiedIssues q
  let r ← (Corp.calculate {x with
    federalAdjustment := x.federalAdjustment + deductionRestoredToIncome credits +
      grossFuelInclusion credits}).toOption
  let us := r.federal
  let l ← limitFromReturn ⟨true,threshold,us.regular,us.addedCAMT,us.foreignCredit,us.tentative,q⟩
  let book ← recordCredits l q credits
  let tax := us.netTax - basketTotal book.used
  let v := {r with federal := {us with netTax := tax}, netTax := r.california.tax + tax}
  return (v,book)

-- Form 3800 lines 7-14. Prior-year minimum tax credit enters after
-- the business credit on Form 8801. Other taxes and refunds stay on
-- their own lines and never enlarge the credit limit.
def ownerLimit (tax : Personal.Federal) (allowance : Nat) : IncomeLimit :=
  let senior := tax.line.nonrefundableCredits - tax.audit.minimumCredit
  ⟨false,(tax.line.regularTax+tax.audit.health.repayment-senior).toNat,
   (tax.line.taxBeforeCredits-senior).toNat,tax.audit.netTentative.toNat,allowance⟩

def postOwnerCredit (v : Personal.Federal) (used : Nat) : Personal.Federal :=
  let x := v.line
  let a := v.audit
  let available := a.minimumCredit + a.minimumCarry
  let reg := x.regularTax + a.health.repayment - (x.nonrefundableCredits - a.minimumCredit)
  let minimum := Capital.minimumCredit available (reg-used) a.netTentative
  let delta := (used:Int) + minimum - a.minimumCredit
  let line := {x with
    nonrefundableCredits := x.nonrefundableCredits + delta
    incomeTaxAfterCredits := x.incomeTaxAfterCredits - delta
    totalTax := x.totalTax - delta
    netTax := x.netTax - delta}
  ⟨line,{a with minimumCredit := minimum,minimumCarry := available-minimum}⟩

theorem prior_minimum_tax_reconciles (v : Personal.Federal) (used : Nat) :
    let r := postOwnerCredit v used
    r.line.netTax + used + r.audit.minimumCredit = v.line.netTax + v.audit.minimumCredit ∧
    r.audit.minimumCredit + r.audit.minimumCarry = v.audit.minimumCredit + v.audit.minimumCarry ∧
    r.line.refundableCredits = v.line.refundableCredits := by
  dsimp only [postOwnerCredit]
  exact ⟨by omega, by omega, rfl⟩

-- One active S corporation in PassThrough.includeBusiness. The base
-- profit is California profit with gross eligible expenses. The elected
-- state PTE tax and corporate franchise tax use that same state profit.
def federalK1Adjustment (x : Personal.Input) (addBack : Nat) : Personal.Input :=
  let r := x.base
  let h := r.household
  let c := r.california
  let corrections := {c.adjustments with otherSubtractions := c.adjustments.otherSubtractions + addBack}
  let owner := {h with otherIncome := h.otherIncome + addBack, qbi := h.qbi + addBack}
  {x with base := {r with household := owner,california := {c with adjustments := corrections}}}

def pendingOwnerCredits (x : Personal.Input) (p : Personal.Prepared)
    (claims : ExpenseLaw.Baskets) (allowance : Nat) (itemizing : Bool)
    : Option (Personal.Federal × IncomeLimit) := do
  let before := Personal.federal x p itemizing
  let l := ownerLimit before allowance
  let used ← ExpenseLaw.use38 (l,claims)
  return (postOwnerCredit before (basketTotal used),l)

def personalWithGBC (r : TaxLaw.Return) (spouseHasCarryOrCurrent : Bool)
    (q : CreditSchedule) : Option (TaxLaw.Receipt × BusinessLedger) := do
  let credits ← verifiedIssues q
  let income87 := grossFuelInclusion credits
  let addBack := deductionRestoredToIncome credits + income87
  let _ ← (California.checkScope r.income.base.year r.income.base.unresolved).toOption
  guard (addBack == 0 || (r.business.isSome && r.income.businessDeduction?.isNone))
  let (b,x) ← match r.business with
    | none => pure (none,r.income)
    | some s => do
      let (posted,input) ← (PassThrough.includeBusiness r.income s).toOption
      let value := posted.federalOrdinaryAndQBI + addBack
      let k := federalK1Adjustment input addBack
      -- IRC §56(a)(7) removes the §87 inclusion from individual AMTI.
      pure (some {posted with federalOrdinaryAndQBI := value},
        {k with otherFederalAMTI := k.otherFederalAMTI - income87})
  let (home,input) ← match r.residenceSale with
    | none => pure (none,x)
    | some sale => do
      let (residence,i) ← (Home.includeSale x sale).toOption
      pure (some residence,i)
  let p ← (Personal.prepare input).toOption
  let allowance := ExpenseLaw.splitThreshold (p.h.filing == .mfs,spouseHasCarryOrCurrent)
  let claims := basketsOf (credits.map IssuedCredit.lot ++ q.otherClaims)
  let elective := pendingOwnerCredits input p claims allowance
  let first ← elective (input.base.federalItemize.getD false)
  let second ← if input.base.federalItemize.isNone then elective true else pure first
  let pick := fun (it : Bool) => if it then second else first
  let choice := Personal.combineElections input p (fun it => (pick it).1)
  let result ← (Personal.checkOutput input p choice).toOption
  let book ← recordCredits (pick result.federal.audit.itemizing).2 q credits
  let pay ← r.payments.mapM (fun payments => (Payments.reconcile input result payments).toOption)
  let unused := b.map (fun k => k.californiaOwnerCredit - result.california.creditsUsed.pte.toNat)
  return (⟨result,home,b,unused,pay⟩,book)

end TaxLaw.BusinessCreditsLaw
