import TaxLaw.RedemptionConsequences
import TaxLaw.PurchasedLosses
namespace TaxLaw.EntityIncomeLaw
open Lean
structure FederalPurchase where
    day : California.Date
    validFederalElection : Bool
    federallyDeemed338eUnderApplicableRegulations : Bool
    earlierContractRemainedBinding : Bool
    deriving Repr,ToJson,FromJson

inductive StatePurchase where
  | priorLaw | boundInParts10_10_2and11 | noSeparatePart11Election
  deriving Repr,DecidableEq,ToJson

def madeElection (x : FederalPurchase) :=
   x.validFederalElection || x.federallyDeemed338eUnderApplicableRegulations

def samePurchase (x : FederalPurchase) :=
    if !x.day.valid then none
    else if !Reorg.sameState x.day.stamp x.earlierContractRemainedBinding then some StatePurchase.priorLaw
    else if madeElection x then some .boundInParts10_10_2and11 else some .noSeparatePart11Election

theorem state_election_follows (x : FederalPurchase) (k : StatePurchase) :
    samePurchase x = some k ↔ x.day.valid ∧
    let bound := x.day.stamp ≥ 20190701 ∧ ¬x.earlierContractRemainedBinding
    (¬bound ∧ k = .priorLaw) ∨
    (bound ∧ madeElection x ∧ k = .boundInParts10_10_2and11) ∨
    (bound ∧ ¬madeElection x ∧ k = .noSeparatePart11Election) := by
    simp [samePurchase,Reorg.sameState]; grind

def purchaseDates (d : California.Date) : Option (Nat × Nat × Nat) :=
   if d.valid && (Reorg.deadline d).valid && (California.Statute.plusDays 1 d).valid
   then some (d.stamp,(California.Statute.plusDays 1 d).stamp,(Reorg.deadline d).stamp) else none

/-- Unadjusted §338(g) deadline. The joint acquisition calculator
    also resolves weekends, holidays, election date and basis. -/
theorem elected_sale_dates (d : California.Date) (v : Nat × Nat × Nat) :
   purchaseDates d = some v ↔
   let tomorrow := California.Statute.plusDays 1 d
   let due := ISO.afterMonths {d with day:=15} 9
   d.valid ∧ due.valid ∧ tomorrow.valid ∧
     v.1=d.stamp ∧ v.2.1=tomorrow.stamp ∧ v.2.2=due.stamp := by
   rcases v with ⟨_,_,_⟩
   simp [purchaseDates,Reorg.deadline]; grind

inductive CreditType where
    | chapter3_5 | minimum23453 | other
    deriving Repr,ToJson,FromJson,DecidableEq

def stateSection383 (c : CreditType) := c != .other
theorem selected_credits (x : CreditType) (b : Bool) :
   some (stateSection383 x) = some b ↔ (b ↔ x = .chapter3_5 ∨ x = .minimum23453) := by
   cases x <;> cases b <;> decide +kernel

deriving instance Repr,ToJson,FromJson for Reorg.Pool, Reorg.Acquisition

/-- Credit use after an ownership change. Input capacity is tax
    attributable to the surviving limitation under the applicable
    regulations, after higher-priority items. -/
def creditRoom (ca : Bool) (p : Reorg.Pool) :=
    let used := p.prechangeCapitalUsed+p.prechangeLossInterestUsed
    if used > p.originalLimit || (used == p.originalLimit && p.remainingTaxCapacity > 0) then none
    else some (p.originalLimit-used,min p.remainingTaxCapacity (if ca then p.localExcess else p.federalExcess))

theorem surviving_credits (ca : Bool) (p : Reorg.Pool) (v : Nat × Nat) :
    creditRoom ca p = some v ↔
    let available := if ca then p.localExcess else p.federalExcess
    v.1+p.prechangeCapitalUsed+p.prechangeLossInterestUsed=p.originalLimit ∧
    (v.1=0 → p.remainingTaxCapacity=0) ∧ v.2≤available ∧ v.2≤p.remainingTaxCapacity ∧
    (v.2=available ∨ v.2=p.remainingTaxCapacity) := by
    rcases v with ⟨_,_⟩
    simp [creditRoom]; grind

theorem excluded_builtin_gains (x : Reorg.Acquisition) (n : Nat) :
    some (Reorg.separateGains x)=some n ↔
    let protectedGain := min x.remainingNetBuiltInGain x.recognizedInPeriod
    let applies := x.acquiredControl1504orReorgACD ∧ ¬x.fiveYearSameGroupAsModified ∧ ¬x.gainIssuerItself
    (¬applies ∧ n=x.totalIncome) ∨ (applies ∧ n=x.totalIncome-protectedGain) := by
    simp [Reorg.separateGains]; grind

structure NoticeChange where
   part11 : Bool
   change : Option California.Date
   deriving Repr,ToJson,FromJson

def disregardedBankNotice (x : NoticeChange) : Bool :=
    x.part11 && x.change.any California.Date.valid

theorem irrespective_of_year (x : NoticeChange) (b : Bool) :
    some (disregardedBankNotice x)=some b ↔
    (b ↔ x.part11 ∧ ∃ d, x.change=some d ∧ d.valid) := by
    cases h : x.change <;> simp [disregardedBankNotice,h] <;> grind

def dischargeRule (yearAndDischarge : California.Date × California.Date) :=
   let (y,d) := yearAndDischarge
   if y.valid && d.valid && y.stamp ≤ d.stamp then some (y.stamp ≥ 19960101 && d.stamp ≥ 19960101) else none
theorem debt_discharge (x : California.Date × California.Date) (n : Bool) :
   dischargeRule x=some n ↔ x.1.valid ∧ x.2.valid ∧ x.1.stamp ≤ x.2.stamp ∧
       (n ↔ 19960101 ≤ x.1.stamp ∧ 19960101 ≤ x.2.stamp) := by
   cases x; cases n <;> simp [dischargeRule] <;> grind

inductive Transition where
   | section633 (other633e displacedByPart11 : Bool)
   | section1006g (paragraph : Nat)
   deriving Repr,ToJson,FromJson

inductive TransitionEffect where
   | preserved | excluded | declaratorySameMannerAndPeriods | outsideDeclaration
   deriving Repr,ToJson,DecidableEq

def whichTransition : Transition → TransitionEffect
   | .section633 e displaced => if e || displaced then .excluded else .preserved
   | .section1006g i => if 0 < i && i ≤ 8 then .declaratorySameMannerAndPeriods else .outsideDeclaration

theorem liquidation_effective_dates (p : Transition) (r : TransitionEffect) :
   some (whichTransition p)=some r ↔
     match p with
     | .section633 e d => ((e ∨ d) ∧ r = .excluded) ∨ (¬e ∧ ¬d ∧ r = .preserved)
     | .section1006g i => (1 ≤ i ∧ i ≤ 8 ∧ r = .declaratorySameMannerAndPeriods) ∨
        ((i=0 ∨ 8<i) ∧ r = .outsideDeclaration) := by
    cases p <;> simp [whichTransition] <;> grind
end TaxLaw.EntityIncomeLaw
