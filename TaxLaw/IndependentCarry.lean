import TaxLaw.CheckFederalCarry

namespace TaxLaw.IndependentCarry
open StatutoryCheck CheckFederalCarry Periods Capital

-- Split the net deficit, allocating at most the short-period
-- deficit to short-term. This also works in fifths for §1256.
def balances (s l : Int) : Gains :=
  let deficit := (-(s+l)).toNat
  let short := min deficit (-s).toNat
  ⟨short,deficit-short⟩

theorem split_deficit (s l : Int) : unused s l = balances s l := by
  simp only [balances,unused,Gains.mk.injEq]
  omega

def corporation (x : CompanyLoss) : CompanyEffect :=
  let s := x.gainsIncludingOrdinaryCarry.short + x.included1212a1
  let l := x.gainsIncludingOrdinaryCarry.long
  let total := (-(s+l)).toNat
  let reserved := min total (expropriations x.foreignLosses)
  let back := chronological (x.earlier.map beforeCorp) (total-reserved)
  let after := Tranches.mk (total-reserved-back.sum) reserved
  if 0 ≤ s+l then .none
  else if x.kind = .ric then .firstDay (balances s l)
  else .carryYears ⟨back,after⟩ (subsequent 0 after x.later)

theorem corporate_before_after (x : CompanyLoss) : company false x = corporation x := by
  rw [company_exact]
  have same (s l : Int) : (-s-l).toNat = (-(s+l)).toNat := by omega
  have zero (s l : Int) : (-(s+l)).toNat = 0 ↔ 0 ≤ s+l := by omega
  have left (n fee : Nat) : n - min n fee = n-fee := by omega
  have kept (n fee : Nat) : n-(n-fee) = min n fee := by omega
  simp only [statuteCompany,corporation,same,zero,left,kept,split_deficit]

/-- The portion of the ordinary offset unused for lack of income
    equals the negative balance of signed TI plus §151, capped at D. -/
def taken (a : PersonLoss) : Nat :=
  let d := min (-(a.g.short+a.g.long)).toNat (standardCap a)
  d - (-(a.incomeBeforeFloor + a.deduction151OrInLieu)).toNat

theorem signed_income (a : PersonLoss) : shortAddition a = taken a := by
  simp only [shortAddition,taken]
  omega

def capacity (a : PersonLoss) :=
  let loss := (-(a.g.short+a.g.long)).toNat
  let contracts := (-a.contractNet).toNat
  min (contracts - standardCap a) (loss - taken a)

theorem eligible_1256 (a : PersonLoss) : agreementBackLimit a = capacity a := by
  simp only [agreementBackLimit,signed_income,split_deficit,balances,capacity]
  omega

def personAmounts (a : PersonLoss) : PersonEffect :=
  let back := if a.estateOrTrust || !a.elected then ⟨0,0,0⟩
    else chronological (a.earlier.map onlyEarlier) (capacity a)
  let s := 5*(a.g.short + taken a) + 2*(back.sum : Int)
  let l := 5*a.g.long + 3*(back.sum : Int)
  ⟨back,back.map mix,balances s l⟩

theorem ordinary_and_elected (a : PersonLoss) : person false a = personAmounts a := by
  rw [owner_exact]
  have h : (if a.estateOrTrust || !a.elected then ⟨0,0,0⟩
    else chronological (a.earlier.map onlyEarlier) (capacity a)) = statuteBack a := by
    simp only [statuteBack,eligible_1256]
    cases a.estateOrTrust <;> cases a.elected <;> rfl
  simp only [statutePerson,personAmounts,h,split_deficit,signed_income,PersonEffect.mk.injEq,true_and]
  congr 1 <;> omega

def predict : Books → Outcome Transfers
  | .company c =>
    match corporation c with
    | .none => .outside
    | .firstDay amounts => .special (.company (.firstDay amounts))
    | .carryYears first later => .ordinary (.company (.carryYears first later))
  | .owner p =>
    let a := account p
    let outcome := personAmounts a
    if a.g.short < -a.g.long then
      match taggedRemainder p outcome with
      | none => .needs tracingNeeded
      | some tag => if outcome.backDollars.sum = 0 then .ordinary (.owner outcome tag)
        else .special (.owner outcome tag)
    else .outside

theorem all_books (x : Books) : CheckFederalCarry.carry.run x = predict x := by
  change CheckFederalCarry.run x = _
  cases x with
  | company c =>
    simp only [CheckFederalCarry.run,predict,corporate_before_after]
    cases corporation c <;> rfl
  | owner p =>
    simp only [CheckFederalCarry.run,predict,ordinary_and_elected]
    cases taggedRemainder p (personAmounts (account p)) <;> simp <;> grind

def underWater (amount151 : Nat) : Owner :=
  {regulated with
    contracts1256 := none, otherItems := some ⟨-1000,-4000⟩
    taxableIncomeBeforeFloor := -2400, deduction151OrInLieu := amount151, election6781D := false}

def carried (o : Owner) : Option Gains :=
  match CheckFederalCarry.run (.owner o) with
  | .ordinary (.owner result _) | .special (.owner result _) => some result.nextFifths
  | _ => none

theorem zero_and_senior :
    carried (underWater 0) = some ⟨2000,20000⟩ ∧
    carried (underWater 6000) = some ⟨0,10000⟩ := by decide +kernel

def losses : CompanyLoss :=
    ⟨.ordinary,⟨-80,-20⟩,0,[⟨true,true,20,0⟩],
      ⟨⟨.ric,100,100⟩,⟨.ordinary,100,100⟩,⟨.reit,100,100⟩⟩,[]⟩

theorem foreign_loss_and_fund :
    CheckFederalCarry.run (.company losses) =
      .ordinary (.company (.carryYears ⟨⟨0,80,0⟩,⟨0,20⟩⟩ [])) ∧
    CheckFederalCarry.run (.company {losses with kind := .ric}) =
      .special (.company (.firstDay ⟨80,20⟩)) := by decide +kernel

end TaxLaw.IndependentCarry
