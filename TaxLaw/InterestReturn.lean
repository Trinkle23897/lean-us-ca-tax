import TaxLaw.BusinessInterest
import TaxLaw.IntegrationChecks

/-! The reported basis is before this interest. No other interest,
    capitalization, apportionment of nonbusiness interest, basis,
    passive, foreign, NOL, excess loss or timing limitations in the
    automatic paths. §163(j) is applied once, in the correct entity. -/
namespace TaxLaw.Interest
open Lean TaxCode.Individual

structure Expense where
  historyFrom : Nat
  preceding : List Receipts
  shelter : Bool
  interest : Nat
  federalCarry : Nat
  incomeIncluded : Nat
  floorIncluded : Nat
  deductedDepreciationAmortizationDepletion : Nat
  otherSignedATIAdjustment : Int
  aggregatedAndOtherwiseDeductibleSameAMT : Bool
  deriving Repr, ToJson, FromJson

def debtFacts (kind : Entity) (before : Int) (p : Expense) : Business :=
  let base := ati ⟨before-p.interest,p.interest,p.floorIncluded,p.incomeIncluded,0,0,0,p.deductedDepreciationAmortizationDepletion,
    p.otherSignedATIAdjustment⟩
  ⟨kind,p.historyFrom,p.preceding,p.shelter,.normal,p.interest,p.federalCarry,
   p.incomeIncluded,p.floorIncluded,base⟩

structure Linked (α : Type) where
  atiForLimit : Int
  expense : BusinessAmounts
  tax : α
  deriving DecidableEq, Repr, ToJson

def gap (b : BusinessAmounts) := (b.federalAllowed:Int) - b.californiaCurrent

def stateChange (a : California.Adjustments) (d : Int) :=
  {a with otherAdditions := a.otherAdditions+d.toNat,
          otherSubtractions := a.otherSubtractions+(-d).toNat}

theorem adjust_signed (a : California.Adjustments) (b : BusinessAmounts) (profit : Int) :
    let t := stateChange a (gap b)
    profit-b.federalAllowed+t.otherAdditions-t.otherSubtractions =
      profit-b.californiaCurrent+a.otherAdditions-a.otherSubtractions := by
  simp only [stateChange,gap]; omega

structure Proprietorship where
  owner : Personal.Input
  /-- The business only. The household return does not yet contain this profit. -/
  profitBeforeInterest : Nat
  totalCurrentReceipts : Nat
  expense : Expense
  deriving Repr, ToJson, FromJson

def soleReturn (r : Proprietorship) : Except String (Linked Personal.Output) := do
  let x := r.owner
  let h := x.base.household
  let c := x.base.california
  let p := r.profitBeforeInterest
  if !r.expense.aggregatedAndOtherwiseDeductibleSameAMT || c.residence.source?.isSome ||
      h.filing != .single || h.seIncome != 0 || h.qbi != 0 || x.selfEmployment?.isSome ||
      c.preferences.business.isSome || r.totalCurrentReceipts < p || x.child.isSome ||
      x.investmentLoan?.isSome || r.expense.incomeIncluded != 0 then
    throw "Only a resident single active Schedule C business with complete receipts and no other QBI"
  -- §164(f)(2). Use the half-SE deduction as computed without §163(j)
  -- for the tentative calculation. Recompute actual SE on the final profit.
  let tentative := {h with seIncome := ((p-r.expense.interest:Nat):Int)}
  let b := debtFacts .individual ((p:Int)-A.halfSeTax tentative) r.expense
  let e ← checkBusiness b
  if max e.federalAllowed e.californiaCurrent > p then
    throw "Business loss, basis and carry limitations require independent review"
  let us := {h with seIncome := (p:Int)-e.federalAllowed}
  let ca := {c with
    adjustments := stateChange c.adjustments (gap e),
    preferences := {c.preferences with
      business := some ⟨r.totalCurrentReceipts,(p:Int)-e.californiaCurrent-A.halfSeTax us,0⟩}}
  let result ← Personal.calculate {x with base := {x.base with household := us,california := ca}}
  return ⟨b.adjustedTaxableIncome,e,result⟩

structure TaxableCompany where
  firm : Corp.Corporation2025
  expense : Expense
  deriving Repr, ToJson, FromJson

def deductCompany (x : Corp.Corporation2025) (us ca : Nat) :=
  {x with federalAdjustment := x.federalAdjustment - us,
          stateAdjustmentBeforeSourcing := x.stateAdjustmentBeforeSourcing-ca}

theorem no_interest_loop (x : Corp.Corporation2025) (u v ca : Nat) (here : Int) (active : Bool) :
    (Corp.combine (deductCompany x u ca) here active).caTaxDeductibleFederally =
    (Corp.combine (deductCompany x v ca) here active).caTaxDeductibleFederally := by rfl

def corpReturn (r : TaxableCompany) : Except String (Linked Corp.Both) := do
  let x := r.firm
  if !r.expense.aggregatedAndOtherwiseDeductibleSameAMT ||
      x.nonbusinessHere != 0 || x.nonbusinessElsewhere != 0 ||
      x.state.solicitation.isSome || x.us.retained.isSome ||
      x.us.group.foreignParented || x.us.erosion.benefits != 0 then
    throw "Need ordinary C corporation with all interest apportioned to business and no competing adjustments"
  let preliminary ← Corp.calculate (deductCompany x 0 r.expense.interest)
  let before := x.operatingProfit+x.federalAdjustment-preliminary.caTaxDeductibleFederally
  let b := debtFacts .c before r.expense
  let e ← checkBusiness b
  let result ← Corp.calculate (deductCompany x e.federalAllowed e.californiaCurrent)
  return ⟨b.adjustedTaxableIncome,e,result⟩

structure Holder where
  shareholder : Personal.Input
  entity : PassThrough.SoleBusiness
  expense : Expense
  deriving Repr, ToJson, FromJson

def changeK1 (x : Personal.Input) (d : Int) :=
  let h := x.base.household
  let c := x.base.california
  {x with base := {x.base with
    household := {h with otherIncome := h.otherIncome-d,qbi := h.qbi-d},
    california := {c with adjustments := stateChange c.adjustments d}}}

def ownerReturn (r : Holder) : Except String (Linked Receipt) := do
  let a := r.entity
  let p := a.profitBeforeEntityStateTaxes
  let paid := a.deductibleFranchiseTaxPaid + a.deductiblePtePaid
  if !r.expense.aggregatedAndOtherwiseDeductibleSameAMT || r.expense.incomeIncluded != 0 ||
      a.includesAllGrossReceipts < p then throw "Review S corporation's income, gross receipts and eligibility"
  let b := debtFacts .s ((p:Int)-paid) r.expense
  let e ← checkBusiness b
  if max e.californiaCurrent e.federalAllowed + paid > p then
    throw "Review negative K-1 or loss restrictions"
  let (base,x) ← PassThrough.includeBusiness r.shareholder
    {a with profitBeforeEntityStateTaxes := p-e.californiaCurrent}
  let inclusion := {base with federalOrdinaryAndQBI := p-paid-e.federalAllowed}
  let tax ← Personal.calculate (changeK1 x (gap e))
  let unused := inclusion.californiaOwnerCredit-tax.california.creditsUsed.pte.toNat
  return ⟨b.adjustedTaxableIncome,e,⟨tax,none,some inclusion,some unused,none⟩⟩

theorem k1 (x : Personal.Input) (d : Int) :
    let h := x.base.household
    let k := (changeK1 x d).base.household
    k.qbi-k.otherIncome = h.qbi-h.otherIncome ∧ k.qbi+d = h.qbi := by
  simp only [changeK1]; omega

def sampleExpense (extra : Nat) : Expense :=
  ⟨2022,(grossSample extra).preceding,false,75000,0,0,0,30000,0,true⟩

def cSample (extra : Nat) : TaxableCompany :=
  let prior := fun n => Corp.Annual.mk 12 100000 100000 n
  let history := List.replicate 4 (prior 31000000) ++ [prior (31000000+extra)]
  let f := Cases.company
  let us := {f.us with group := {f.us.group with history}, adjustedFinancialIncome := 55000}
  ⟨{f with us,operatingProfit := 130000},sampleExpense extra⟩

def sSample (extra : Nat) : Holder :=
  let a := {Cases.sBusiness with
    profitBeforeEntityStateTaxes := 130000,memberElects := false,priorPte := 0,
    timelyJunePayment := 0,deductibleFranchiseTaxPaid := 0,deductiblePtePaid := 0}
  ⟨Cases.baseline,a,sampleExpense extra⟩

def soleSample : Proprietorship :=
  ⟨Cases.baseline,130000,32000000,sampleExpense 1⟩

end TaxLaw.Interest
