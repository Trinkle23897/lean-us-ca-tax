import TaxLaw.PassiveItems

namespace TaxLaw.Passive

/-! §49. Amounts already apportioned like the §38 credit. Identify
    nonrecourse once at owner level, including protected and other
    prescribed debt. The four-fifths test uses all nonrecourse
    financing for the property, not a separate limit per lender. -/
structure Finance where
  allocated : Nat
  convertible : Bool
  lender : Lender
  deriving Repr, Lean.FromJson, Lean.ToJson

def deemedSLiability (l : Lender) (recourseAtS active managerWhole12 : Bool)
    (fullTimeNonOwnersWhole12 : Nat) :=
  independent false l && recourseAtS && active && managerWhole12 && 3 ≤ fullTimeNonOwnersWhole12

structure Investment where
  riskTaxpayerActivityAndCoveredBase : Bool
  base : Nat
  purchasedFromRelated : Bool
  nonrecourseTranches : List Finance
  deriving Repr, Lean.FromJson, Lean.ToJson

def nonrecourseTotal (x : Investment) := (x.nonrecourseTranches.map Finance.allocated).sum
def qualifiesDebt (x : Investment) (f : Finance) :=
  !x.purchasedFromRelated && 5*nonrecourseTotal x ≤ 4*x.base && !f.convertible &&
    (f.lender.governmentOrGovernmentGuaranteed || independent false f.lender)

def nonqualified (x : Investment) :=
  (x.nonrecourseTranches.map (fun f => if qualifiesDebt x f then 0 else f.allocated)).sum

def initialBase (x : Investment) := x.base-nonqualified x

theorem aggregate_eighty (x : Investment) (tooMuch : 4*x.base < 5*nonrecourseTotal x) :
    initialBase x = x.base-nonrecourseTotal x := by
  unfold initialBase nonqualified
  have h : ∀ f, qualifiesDebt x f = false := by
    intro f; simp [qualifiesDebt,Nat.not_le.mpr tooMuch]
  simp [h,nonrecourseTotal]

def exampleBase (borrowing : Nat) : Investment :=
  ⟨true,100000,false,[⟨borrowing,false,⟨false,true,false,false,false,false⟩⟩]⟩

theorem financing_cliff :
    initialBase (exampleBase 80000) = 100000 ∧
      initialBase (exampleBase 80001) = 19999 := by decide +kernel

structure Update where
  /-- Original year controls credit rates and §50(a).
      Incremental credit earned or recapture due now. -/
  serviceYear : Nat
  effectYear : Nat
  creditBaseChange : Int
  additionalTaxIneligibleAsCreditBase : Nat
  deriving DecidableEq, Repr

def financedLater (first current lastNonqualified closingNonqualified
    decreaseThroughFinancedProperty increaseOnlyByDebtTransferAgreedAfterYear
    historicalCreditDecrease : Nat) : Option Update :=
  if current ≤ first then none else
  let adjusted : Int := (closingNonqualified:Int) - lastNonqualified + decreaseThroughFinancedProperty -
    increaseOnlyByDebtTransferAgreedAfterYear
  some ⟨first,current,-adjusted,if adjusted > 0 then historicalCreditDecrease else 0⟩

theorem surrender_excluded (previous now : Nat) (lower : now ≤ previous) (first current tax : Nat)
    (later : first < current) :
    financedLater first current previous now (previous-now) 0 tax =
       some ⟨first,current,0,0⟩ := by
  have exactChange : (now:Int)-previous+(previous-now:Nat) = 0 := by omega
  simp [financedLater,exactChange,Nat.not_le.mpr later]

structure CreditBase where
  applies : Bool
  nonQualified : Nat
  left : Nat
  deriving DecidableEq, Repr, Lean.ToJson

def creditBaseCase (x : Investment) : CreditBase :=
  if x.riskTaxpayerActivityAndCoveredBase then ⟨true,nonqualified x,initialBase x⟩
  else ⟨false,0,x.base⟩

end TaxLaw.Passive
