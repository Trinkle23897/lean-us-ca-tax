import TaxLaw.OwnerReportAndSpecialTax
namespace TaxLaw.SubSLaw
open Lean
open SmallFirm
def move (x : Basis) := if validBasis x then some (position x) else none
def ClosingLedger (x : Basis) (v : Movement) :=
 x.debtBasis≤x.debtFace ∧ x.noteRepaid≤x.debtFace ∧
 v=position x ∧ x.debtBasis+v.debtRestored≤x.debtFace ∧
 v.basisAllowed+v.heldOver=x.eligibleLossesAndCarry ∧
 v.distributionCapitalGain=(payout x.distribution).2.1-(x.paidInOrOpening+x.increases)
theorem unused_after_payout (x : Basis) (v : Movement) :
 move x=some v ↔ ClosingLedger x v := by
 simp only [move,validBasis,ClosingLedger,Bool.and_eq_true,decide_eq_true_eq]
 split
 · rename_i w
   have h:=separate_lots x
   dsimp only at h
   have k:=(restore_first x w.1).1
   change x.debtBasis+(position x).debtRestored≤x.debtFace at k
   constructor
   · intro e
     cases Option.some.inj e
     exact ⟨w.1,w.2,rfl,k,by omega,h.2⟩
   · rintro ⟨_,_,rfl,_⟩;rfl
 · simp;grind

/-- Reported taxable income includes changes on redetermination.
    'eligibleGift' is an allowed §170(c) property contribution.
    Explicitly limit the question to value at least tax basis. -/
structure BasisItems where
 taxableRequired : Nat
 originallyReturned : Nat
 redetermination : Int
 exemptReportedIncome : Nat
 excessDepletion : Nat
 nonCapitalDisallowedCosts : Nat
 oilGasDeduction : Nat
 oilGasShareOfBasis : Nat
 eligibleGift : Nat
 giftBasis : Nat
 separatelyStatedLossAndNetOrdinaryLoss : Nat
 worthlessSecurityOrDebtThisYear : Bool
 deriving Repr,ToJson,FromJson
structure BeforeLimit where
 increase : Nat
 initialExpenses : Nat
 testsAgainstBasis : Nat
 outsideLossLimitation : Nat
 beforeWorthlessDeduction : Bool
 deriving Repr,ToJson,DecidableEq
def countedItems (x : BasisItems) : Option BeforeLimit :=
 let declared:=(x.originallyReturned+x.redetermination).toNat
 if x.giftBasis≤x.eligibleGift then
  some ⟨min declared x.taxableRequired+x.exemptReportedIncome+x.excessDepletion,
   x.nonCapitalDisallowedCosts+min x.oilGasDeduction x.oilGasShareOfBasis,
   x.separatelyStatedLossAndNetOrdinaryLoss+x.giftBasis,x.eligibleGift-x.giftBasis,x.worthlessSecurityOrDebtThisYear⟩
 else none
theorem property_gift_exception (x : BasisItems) (v : BeforeLimit) :
 countedItems x=some v ↔
 v.outsideLossLimitation+x.giftBasis=x.eligibleGift ∧
 v.outsideLossLimitation+v.testsAgainstBasis=x.eligibleGift+x.separatelyStatedLossAndNetOrdinaryLoss ∧
 v.increase=x.exemptReportedIncome+x.excessDepletion+
   min x.taxableRequired (x.originallyReturned+x.redetermination).toNat ∧
 v.initialExpenses=x.nonCapitalDisallowedCosts+min x.oilGasDeduction x.oilGasShareOfBasis ∧
 v.beforeWorthlessDeduction=x.worthlessSecurityOrDebtThisYear := by
 cases v
 simp [countedItems];grind
def amounts : BasisItems := ⟨20000,15000,-3000,4000,1200,400,2600,1400,13000,7000,25000,true⟩
end TaxLaw.SubSLaw
