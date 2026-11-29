import TaxLaw.ResearchCosts
import TaxLaw.InterestReturn

namespace TaxLaw.Research
open Lean

inductive Recovery where
  | existing (regularThisYear : Nat)
  | oneYear | twoYears
  deriving Repr, ToJson, FromJson

/-- Rev. Proc. 2025-28 §7. No retroactive election on any of
    these domestic 2022-24 balances, already deducted by California. -/
def recovery (b : Nat) : Recovery → Nat
  | .existing n => min n b
  | .oneYear => b
  | .twoYears => (b+1)/2

theorem transition_fits (b : Nat) (r : Recovery) :
    recovery b r + (b-recovery b r) = b := by cases r <;> simp only [recovery] <;> omega

structure Firm where
  company : Corp.Corporation2025
  domesticResearch : Nat
  foreignResearch : Nat
  priorDomesticFederalBasis : Nat
  priorElection : Recovery
  usQRE : History
  caQRE : History
  reducedUS : Bool
  reducedCA : Bool
  /-- Calendar standalone domestic nonbank, credits and costs tested
      separately, no group aggregation, §59(e), §174A deferral,
      tax-exempt grants, attribution, payroll election or other offsets. -/
  eligibleHistoryAndValidASCElectionsNoOtherCredits : Bool
  deriving Repr, ToJson, FromJson

structure Claim where
  grossCredit : Nat
  credit : Coordination
  deductedNow : Nat
  carryDomesticBasis : Nat
  carryForeignBasis : Nat
  usedCredit : Nat
  unusedCredit : Nat
  deriving DecidableEq, Repr, ToJson

def claim (gross : Nat) (c : Coordination) (expense prior foreignRoom used : Nat) : Claim :=
  ⟨gross,c,expense,prior,foreignRoom,min used c.earned,c.earned-used⟩

theorem credit_remaining (n : Nat) (c : Coordination) (e p f a : Nat) :
    let t := claim n c e p f a
    t.usedCredit+t.unusedCredit = c.earned := by simp only [claim]; omega

structure Result where
  federal : Claim
  california : Claim
  company : Corp.Both
  deriving Repr, ToJson

def creditNet (t : Corp.Both) (earned : Nat) : Corp.Both :=
  let k := min earned (corpRoom t.federal.netTax)
  let us := {t.federal with netTax := t.federal.netTax-k}
  {t with federal := us,netTax := t.california.tax+us.netTax}

theorem current_deduction (t : Corp.Both) (k : Nat) :
    (creditNet t k).caTaxDeductibleFederally = t.caTaxDeductibleFederally ∧
    (creditNet t k).netTax = (creditNet t k).federal.netTax+t.california.tax := by
  simp [creditNet,Int.add_comm]

def calculate (x : Firm) : Except String Result := do
  let f := x.company
  let c := f.state
  let .allHere := c.apportionment | throw "Business income must all be allocated to California"
  if !x.eligibleHistoryAndValidASCElectionsNoOtherCredits ||
      x.caQRE.current > x.domesticResearch || x.usQRE.current > x.domesticResearch ||
      c.bankOrFinancial || c.solicitation.isSome || c.priorMinimumCredit != 0 ||
      c.businessAboveTMT != 0 || c.businessBelowTMT != 0 || c.lowIncomeHousingCredit != 0 ||
      c.unusedSpecialCreditAgainstAMT != 0 || f.us.retained.isSome ||
      f.us.regularFTC != 0 || f.us.erosion.benefits != 0 || Corp.applicable f.us.group then
    throw "Review group, credit elections, research expenses, CAMT, BEAT, FTC or competing offsets"
  if let .existing n := x.priorElection then
    if n > x.priorDomesticFederalBasis then throw "Exhausted prior research basis"
  let gross := asc false x.usQRE
  let stateGross := asc true x.caQRE
  let fed := coordinate 2100 ⟨gross,x.reducedUS⟩
  let ca := caOffset .regular ⟨stateGross,x.reducedCA⟩
  let now := recognized x.foreignResearch 180 6
  let old := recovery x.priorDomesticFederalBasis x.priorElection
  let u := x.domesticResearch-fed.reducesExpense+now+old
  let v := x.domesticResearch-ca.reducesExpense+x.foreignResearch
  let prior ← Corp.calculate (Interest.deductCompany
    {f with state := {c with businessBelowTMT := ca.earned}} u v)
  let result := creditNet prior fed.earned
  return ⟨claim gross fed u (x.priorDomesticFederalBasis-old) (x.foreignResearch-now)
      (prior.federal.netTax-result.federal.netTax),
    claim stateGross ca v 0 0 prior.california.credits.toNat,result⟩

def lab (gap reduced : Bool) (method : Recovery := .oneYear) : Firm :=
  let history := History.mk 60000 20000 (if gap then 0 else 20000) 20000
  ⟨{Cases.company with operatingProfit := 180000},70000,30000,20000,method,history,history,reduced,reduced,true⟩

end TaxLaw.Research
