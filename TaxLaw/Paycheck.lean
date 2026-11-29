import TaxLaw.PremiumPay

namespace TaxLaw.ExtraPay
open TaxCode.Individual Lean

structure Lines where
  tips : List Tip := []
  hoursPaid : List Shift := []
  deriving Repr, ToJson, FromJson

def worker (ssn : Bool) (p : Lines) : Worker := ⟨ssn,[⟨p.tips,none⟩],p.hoursPaid⟩
def paid (p : Lines) := (p.tips.map Tip.retained).sum + (p.hoursPaid.map Shift.amount).sum

structure Claim where
  before : Personal.Input
  head : Lines
  spouse : Option Lines
  disjointPaymentsAlreadyInWagesFlsaAndEvidenceConfirmed : Bool
  deriving Repr, ToJson, FromJson

structure Effect where
  eligibleTips : Nat
  eligibleOT : Nat
  deduction224 : Int
  deduction225 : Int
  owner : Personal.Output
  deriving Repr, ToJson

def calculate (x : Claim) : Except String Effect := do
  let r := x.before
  let h := r.base.household
  let e := r.elections
  if !x.disjointPaymentsAlreadyInWagesFlsaAndEvidenceConfirmed || !e.earnerEmploymentSSN ||
      h.qualifiedTips != 0 || h.qualifiedOvertime != 0 || h.seIncome != 0 ||
      x.spouse.isSome != (h.filing == .mfj) || Personal.has2555 r || r.child.isSome ||
      r.base.california.residence.source?.isSome || r.selfEmployment?.isSome ||
      (paid x.head : Int) > h.wages-h.wagesSpouse ||
      (((x.spouse.map paid).getD 0):Nat) > h.wagesSpouse.toNat then
    throw "Use disjoint employee payments already in W-2 wages. Check each earner SSN, pay type and FLSA records"
  let p := Pair.mk 2025 h.filing (worker e.headEmploymentSSN x.head)
    (x.spouse.map (worker e.spouseEmploymentSSN)) 0
  let q := combined p
  let hh := {h with qualifiedTips := q.1, qualifiedOvertime := q.2}
  let y ← Personal.calculate {r with base := {r.base with household := hh}}
  let context := {p with modifiedAGI := y.federal.line.agi + y.events.excludedWages}
  return ⟨q.1,q.2,permitted true context,permitted false context,y⟩

def server (amount : Nat) : Tip :=
  ⟨102,true,.moneyOrCashSettlement,true,false,false,false,false,false,false,true,amount⟩

def diner (voluntary : Bool) : Claim :=
  let original := {server 18000 with voluntaryNegotiationFreeChosenByPayor := voluntary}
  ⟨Cases.baseline,⟨[original,server 2000],[]⟩,none,true⟩

def overtime (required premiumOnly : Bool) : Claim :=
  let s : Shift := ⟨required,true,false,
    if premiumOnly then .premiumDouble else .entireDouble, if premiumOnly then 10000 else 20000⟩
  ⟨Cases.baseline,⟨[],[s]⟩,none,true⟩

def couples (bothValid : Bool) : Claim :=
  let x := Cases.baseline
  let h := {x.base.household with
    filing := .mfj, spouse := some {age := 34}, wages := 200000, wagesSpouse := 100000}
  let r := {x with base := {x.base with household := h},
                   elections := {x.elections with spouseEmploymentSSN := bothValid}}
  ⟨r,⟨[server 15000],[]⟩,some ⟨[server 20000],[]⟩,true⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem one_earner :
    (calculate (couples true)).toOption.map (·.deduction224) = some 25000 ∧
    (calculate (couples false)).toOption.map (·.deduction224) = some 15000 := by decide +kernel

theorem double_time :
    let f := fun us staged => (calculate (overtime us staged)).toOption.map
      (fun z => (z.deduction225,z.owner.federal.line.agi,z.owner.california.worldAGI))
    f true true = some (5000,100000,100000) ∧ f true false = f true true ∧
    f false false = some (0,100000,100000) := by decide +kernel

end TaxLaw.ExtraPay
