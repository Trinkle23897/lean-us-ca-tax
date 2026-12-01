import TaxLaw.StatutoryCheck
import TaxLaw.PremiumPay

namespace TaxLaw.CheckFederalTips
open Lean StatutoryCheck

open ExtraPay (Medium)

-- The Treasury list in TD 10044. A code is assigned by matching
-- work actually performed to the description, not by job title.
def occupation (code : Nat) : Prop :=
  (code / 100 = 1 ∧ 1 ≤ code % 100 ∧ code % 100 < 11) ∨
  (code / 100 = 2 ∧ 1 ≤ code % 100 ∧ code % 100 < 12) ∨
  (code / 100 = 3 ∧ 1 ≤ code % 100 ∧ code % 100 < 5) ∨
  (code / 100 = 4 ∧ 1 ≤ code % 100 ∧ code % 100 < 10) ∨
  (code / 100 = 5 ∧ 1 ≤ code % 100 ∧ code % 100 < 11) ∨
  (code / 100 = 6 ∧ 1 ≤ code % 100 ∧ code % 100 < 12) ∨
  (code / 100 = 7 ∧ 1 ≤ code % 100 ∧ code % 100 < 7) ∨
  (code / 100 = 8 ∧ 1 ≤ code % 100 ∧ code % 100 < 11)

theorem occupation_exact (n : Nat) : ExtraPay.listed n = true ↔ occupation n := by
  simp only [ExtraPay.listed,occupation,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc]
  repeat' apply or_congr
  all_goals omega

-- Numerator and denominator of the larger relevant direct holding
-- on the day of receipt, through the listed passthroughs if needed.
inductive Owner where
  | unrelated
  | corporateVoteOrValue (part whole : Nat)
  | partnerCapitalOrProfit (part whole : Nat)
  | otherBeneficial (part whole : Nat)
  deriving Repr, ToJson, FromJson

def Owner.valid : Owner → Bool
  | .unrelated => true
  | .corporateVoteOrValue a b | .partnerCapitalOrProfit a b | .otherBeneficial a b => b > 0 && a ≤ b

def Owner.bar : Owner → Bool
  | .unrelated => false
  | .corporateVoteOrValue a b | .partnerCapitalOrProfit a b => decide (20*a ≥ b)
  | .otherBeneficial a b => decide (20*a > b)

def ownershipOK : Owner → Prop
  | .unrelated => True
  | .corporateVoteOrValue a b | .partnerCapitalOrProfit a b => 100*a < 5*b
  | .otherBeneficial a b => 100*a ≤ 5*b

theorem ownership_exact (o : Owner) : o.bar = false ↔ ownershipOK o := by
  cases o <;> simp [Owner.bar,ownershipOK] <;> omega

inductive Document where
  | w2Box7 | w2With4070 | w2WithEmployerBreakdown | w2WithTRDAorGITCA | form4137
  | miscWithRecords | necWithRecords | kWithRecords | absent
  deriving Repr, DecidableEq, ToJson, FromJson

def documented (employee : Bool) (d : Document) :=
  match d with
  -- §1.224-1(d)(2) accepts a valid 2025 aggregate statement,
  -- including a payment platform statement issued to an employee.
  | .miscWithRecords | .necWithRecords | .kWithRecords => true
  | .absent => false
  | _ => employee

def statement (employee : Bool) (d : Document) : Prop :=
  (employee = true ∧ d ∈ [.w2Box7,.w2With4070,.w2WithEmployerBreakdown,.w2WithTRDAorGITCA,.form4137]) ∨
  d ∈ [.miscWithRecords,.necWithRecords,.kWithRecords]

theorem statement_exact (b : Bool) (d : Document) :
    documented b d = true ↔ statement b d := by
  cases b <;> cases d <;> simp [documented,statement]

inductive Activity where
  | permitted | criminalOffense | prostitution | pornography
  deriving Repr, DecidableEq, ToJson, FromJson

structure Receipt where
  ttocForActualServices : Nat
  medium : Medium
  paidCents : Nat
  requiredOrDistributedCents : Nat
  payorMayWithholdWithoutConsequence : Bool
  payorDeterminesAmount : Bool
  negotiated : Bool
  tipPool : Bool
  supervisorOrManager : Bool
  service : Activity
  employerUltimatePayor : Bool
  directHolding : Owner
  reclassifiedWagesOrOtherIncome : Bool
  record : Document
  deriving Repr, ToJson, FromJson

-- Notice 2025-69 treats both listed employees and nonemployees
-- as working outside a specified service business during transition.
-- With transition=false retain the result under §224(d)(2)(B) alone.
def asTip (employee sstb transition : Bool) (r : Receipt) : ExtraPay.Tip :=
  ⟨r.ttocForActualServices,true,r.medium,
    r.payorMayWithholdWithoutConsequence && r.payorDeterminesAmount && !r.negotiated,
    r.service != .permitted || r.reclassifiedWagesOrOtherIncome,
    (employee && r.employerUltimatePayor) || r.directHolding.bar,
    r.tipPool,r.supervisorOrManager,sstb,transition,documented employee r.record,
    r.paidCents - r.requiredOrDistributedCents⟩

def qualified (employee sstb transition : Bool) (r : Receipt) : Prop :=
  statement employee r.record ∧ occupation r.ttocForActualServices ∧
  (r.medium = .moneyOrCashSettlement ∨ r.medium = .readilyExchangeableFixedAmount) ∧
  r.payorDeterminesAmount = true ∧ r.payorMayWithholdWithoutConsequence = true ∧ r.negotiated = false ∧
  (sstb = true → transition = true) ∧ r.service = .permitted ∧
  (r.tipPool = true → employee = true ∧ r.supervisorOrManager = false) ∧
  (employee = true → r.employerUltimatePayor = false) ∧ ownershipOK r.directHolding ∧
    r.reclassifiedWagesOrOtherIncome = false

theorem tip_exact (e s tr : Bool) (r : Receipt) :
    ExtraPay.qualifyingTip e (asTip e s tr r) = true ↔ qualified e s tr r := by
  simp [ExtraPay.qualifyingTip,ExtraPay.cash,asTip,qualified,← statement_exact,← occupation_exact,← ownership_exact]
  grind

structure Trade where
  otherGrossCents : Int
  deductionsExcluding224Cents : Nat
  deriving Repr, ToJson, FromJson

structure Work where
  receipts : List Receipt
  nonemployee : Option Trade
  employerOrOwnBusiness199A : Bool
  deriving Repr, ToJson, FromJson

def Work.valid (w : Work) :=
  w.receipts.all (fun r => r.directHolding.valid && r.requiredOrDistributedCents ≤ r.paidCents)

def amount (transition : Bool) (w : Work) :=
  let ts := w.receipts.map (asTip w.nonemployee.isNone w.employerOrOwnBusiness199A transition)
  let other : Option Int := w.nonemployee.map (fun b => b.otherGrossCents + ((ts.map ExtraPay.Tip.retained).sum : Int) -
    (b.deductionsExcluding224Cents : Int))
  ExtraPay.qualifying ⟨ts,other⟩

noncomputable def tipSum (e s tr : Bool) (rs : List Receipt) : Nat := by
  classical
  exact ((rs.filter (fun r => decide (qualified e s tr r))).map
    (fun r => r.paidCents-r.requiredOrDistributedCents)).sum

theorem eligible_sum (e s tr : Bool) (rs : List Receipt) :
    ((rs.map (asTip e s tr)).map (ExtraPay.selected e)).sum = tipSum e s tr rs := by
  classical
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.map_cons,List.sum_cons,ih,tipSum,ExtraPay.selected,tip_exact]
    by_cases h : qualified e s tr r <;> simp [h,asTip]

noncomputable def serviceAmount (tr : Bool) (w : Work) : Nat :=
  let cash := tipSum w.nonemployee.isNone w.employerOrOwnBusiness199A tr w.receipts
  match w.nonemployee with
  | none => cash
  | some b =>
    let listed := (w.receipts.map (fun r => r.paidCents-r.requiredOrDistributedCents)).sum
    let profit := b.otherGrossCents - b.deductionsExcluding224Cents + listed
    if profit ≤ 0 then 0 else if (cash : Int) ≤ profit then cash else profit.toNat

theorem limit_each_trade (tr : Bool) (w : Work) : amount tr w = serviceAmount tr w := by
  cases h : w.nonemployee <;>
    simp only [h,amount,ExtraPay.qualifying,serviceAmount,Option.map,Option.isNone,eligible_sum]
  simp only [List.map_map,Function.comp_def,asTip]
  split <;> (try split) <;> omega

def cafe : Receipt :=
  ⟨101,.moneyOrCashSettlement,760000,10000,true,true,false,false,false,.permitted,false,.unrelated,false,.w2Box7⟩

theorem direct_platform_tip :
    let entry := {cafe with paidCents := 1000, requiredOrDistributedCents := 0, record := .kWithRecords}
    amount true ⟨[entry],none,false⟩ = 1000 ∧
    amount true ⟨[{entry with record := .absent}],none,false⟩ = 0 := by decide +kernel

theorem ownership_pool_and_loss :
    amount true ⟨[{cafe with directHolding := .corporateVoteOrValue 5 100}],none,false⟩ = 0 ∧
    amount true ⟨[{cafe with directHolding := .otherBeneficial 5 100}],none,false⟩ = 750000 ∧
    amount true ⟨[{cafe with tipPool := true, supervisorOrManager := true}],none,false⟩ = 0 ∧
    amount true ⟨[{cafe with record := .necWithRecords}],some ⟨600000,1000000⟩,false⟩ = 350000 ∧
    amount false ⟨[cafe],none,true⟩ = 0 ∧ amount true ⟨[cafe],none,true⟩ = 750000 :=
  by decide +kernel

end TaxLaw.CheckFederalTips
