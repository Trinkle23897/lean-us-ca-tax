import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalCapitalCharacter
import TaxLaw.CheckFederalStatus

namespace TaxLaw.CheckFederalPersonalRates
open Lean StatutoryCheck

open CheckFederalOrdinary (Income Owner)
open CheckFederalRateBands (Mix Tax)
open CheckFederalCapitalCharacter (Ledger)

-- A status determination can be coupled to the full §63 calculation
-- or to a reported §63 amount. In the first case the family supplies
-- both the filing status and the §7703 facts used for deductions.
inductive Source where
  | returnBasis (facts : CheckFederalOrdinary.Basis)
  | statusAndAmount (household : CheckFederalStatus.Facts) (taxableDollars : Nat)
  | statusAndDeductions (household : CheckFederalStatus.Facts) (deductions : CheckFederalStandard.Return)
  deriving Repr, ToJson, FromJson

def attach (h : CheckFederalStatus.Facts) (s : CheckFederalStatus.Status) (r : CheckFederalStandard.Return) :=
  {r with persons := {r.persons with household := h.household,filing := s.filing}}

def obtain : Source → Option Income
  | .returnBasis x => CheckFederalOrdinary.obtain x
  | .statusAndAmount h t => if CheckFederalStatus.valid h then
      some ⟨.individual (CheckFederalStatus.choose h).filing false,t⟩ else none
  | .statusAndDeductions h r => if CheckFederalStatus.valid h then
      CheckFederalOrdinary.obtain (.deducted (attach h (CheckFederalStatus.choose h) r)) else none

noncomputable def income : Source → Option Income
  | .statusAndAmount h t => if !CheckFederalStatus.valid h then none else
      some ⟨.individual (CheckFederalStatus.classified h).filing false,t⟩
  | .statusAndDeductions h r => if !CheckFederalStatus.valid h then none else
      CheckFederalOrdinary.chapter1 (.deducted (attach h (CheckFederalStatus.classified h) r))
  | .returnBasis x => CheckFederalOrdinary.chapter1 x

theorem rate_subject (s : Source) : obtain s = income s := by
  cases s <;> simp [obtain,income,CheckFederalStatus.filing_categories,
    CheckFederalOrdinary.taxable_basis] <;> grind

inductive Character where
  | formLines (reported : Mix)
  | transactions (records : Ledger)
  deriving Repr, ToJson, FromJson

def mix : Character → Option Mix
  | .formLines m => some m
  | .transactions p => if p.dividends.all CheckFederalCapitalCharacter.documented then
    some (CheckFederalCapitalCharacter.character p) else none

noncomputable def statutoryMix : Character → Option Mix
  | .transactions p => if p.dividends.all CheckFederalCapitalCharacter.documented then
      some (CheckFederalCapitalCharacter.sectionH p) else none
  | .formLines m => some m

theorem preferential_income (x : Character) : mix x = statutoryMix x := by
  cases x <;> simp [mix,statutoryMix,CheckFederalCapitalCharacter.rate_characters]

-- IRS 1040 line 16 Foreign Earned Income Tax Worksheet. Reduce
-- capital before dividends. Excess losses use the 28% class first.
def stacked (t : Nat) (m : Mix) : Mix :=
  let excess := (m.capital+m.qualifiedDividends)-t
  ⟨m.capital-excess,m.qualifiedDividends-(excess-m.capital),
    m.collectiblesAnd1202-excess,m.unrecaptured1250-(excess-m.collectiblesAnd1202)⟩

def preserve (t : Nat) (m : Mix) : Mix :=
  let all := m.capital+m.qualifiedDividends
  let left := min t all
  let high := m.collectiblesAnd1202+m.unrecaptured1250
  let after := high+left-all
  ⟨left-m.qualifiedDividends,min m.qualifiedDividends left,
    after-m.unrecaptured1250,min m.unrecaptured1250 after⟩

theorem excess_first (t : Nat) (m : Mix) : stacked t m = preserve t m := by
  simp only [stacked,preserve,Mix.mk.injEq]
  omega

structure Annual where
  source : Source
  amounts : Character
  excludedOrDeducted2555 : Nat := 0
  relatedUnavailableDeductions : Nat := 0
  deriving Repr, ToJson, FromJson

def offset (a : Annual) (i : Income) :=
  if i.taxable == 0 then 0 else a.excludedOrDeducted2555-a.relatedUnavailableDeductions

structure Assessment where
  owner : Owner
  initialTaxableDollars : Nat
  combinedIncomeRateTest : CheckFederalRateBands.Tax
  foreignOffsetDollars : Nat
  regularFormDollars : Nat
  deriving Repr, DecidableEq, ToJson

def assess (i : Income) (m : Mix) (extra : Nat) : Assessment :=
  let gains := if extra == 0 then m else stacked i.taxable m
  let before := CheckFederalRateBands.assess i.owner (i.taxable+extra) gains
  let cut := if extra == 0 then 0 else (CheckFederalOrdinary.ordinary i.owner extra).toNat
  ⟨i.owner,i.taxable,before,cut,before.taxFormDollars-cut⟩

def amount (i : Income) (m : Mix) (extra : Nat) : Assessment :=
  if extra > 0 then
    let b := CheckFederalRateBands.ruleH i.owner (extra+i.taxable) (preserve i.taxable m)
    let owed := (CheckFederalOrdinary.ordinaryDue i.owner extra).toNat
    ⟨i.owner,i.taxable,b,owed,b.taxFormDollars-min owed b.taxFormDollars⟩
  else
    let base := CheckFederalRateBands.ruleH i.owner i.taxable m
    ⟨i.owner,i.taxable,base,0,base.taxFormDollars⟩

theorem ordinary_and_foreign (i : Income) (m : Mix) (extra : Nat) :
    assess i m extra = amount i m extra := by
  simp only [assess,amount,excess_first,CheckFederalRateBands.smaller_amount,
    CheckFederalOrdinary.ordinary_exact,Nat.add_comm extra]
  by_cases h : extra = 0
  · simp [h]
  · simp [h,show extra > 0 by omega]; omega

def taxableRecords := "Complete the household and section 63 records"
def incomeRecords := "Reconcile dividend record dates, overlapping risk days, amounts and fund shares"
def annualization := "Provide section 443 annualized income as reported63 before applying the section 1 schedule"
def estateForeign := "Form 2555 exclusions and deductions belong on individual returns"

def limitation (a : Annual) (i : Income) : Option String :=
  match i.owner with
  | .individual _ true => match a.source with
      | .returnBasis (.reported63 _) => none
      | _ => some annualization
  | .individual _ false => none
  | _ => if a.excludedOrDeducted2555 > 0 then some estateForeign else none

def run (a : Annual) : Outcome Assessment :=
  match obtain a.source with
  | none => .needs taxableRecords
  | some i => if let some reason := limitation a i then .needs reason else
    if i.taxable == 0 then .ordinary (assess i {} 0) else
    match mix a.amounts with
    | none => .needs incomeRecords
    | some m => .ordinary (assess i m (offset a i))

def law (a : Annual) (y : Outcome Assessment) : Prop :=
  (income a.source = none ∧ y = .needs taxableRecords) ∨
  ∃ i, income a.source = some i ∧
   ((∃ reason, limitation a i = some reason ∧ y = .needs reason) ∨
    (limitation a i = none ∧
      ((i.taxable = 0 ∧ y = .ordinary (amount i {} 0)) ∨
       (i.taxable > 0 ∧ ((statutoryMix a.amounts = none ∧ y = .needs incomeRecords) ∨
        ∃ m, statutoryMix a.amounts = some m ∧ y = .ordinary (amount i m (offset a i)))))))

theorem annual_due (a : Annual) (y : Outcome Assessment) : run a = y ↔ law a y := by
  simp only [run,law,← rate_subject,← preferential_income,← ordinary_and_foreign]
  cases obtain a.source with
  | none => simp; exact eq_comm
  | some i =>
    cases h : limitation a i <;> cases mix a.amounts <;> simp [h] <;> grind

def ownerReturn : Annual :=
  ⟨.returnBasis (.reported63 ⟨.individual .single false,710000⟩),
    .transactions {
      longBefore1059 := 240000,dividends := [(Taxable.exampleLot true).item],
      percentageLimited1202 := 14000, eligibleDepreciation1250Ex1231 := 17000},0,0⟩

theorem foreign_bands_and_zero :
    stacked 3000 ⟨4000,1000,100,3000⟩ = ⟨2000,1000,0,1100⟩ ∧
    (assess ⟨.individual .mfj false,50000⟩ ⟨30000,20000,0,0⟩ 0).regularFormDollars = 0 ∧
    (assess ⟨.individual .mfj false,50000⟩ ⟨30000,20000,0,0⟩ 100000).regularFormDollars = 7500 := by
  decide +kernel

end TaxLaw.CheckFederalPersonalRates
