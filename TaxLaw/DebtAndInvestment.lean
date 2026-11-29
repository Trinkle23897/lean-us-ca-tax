import TaxLaw.AssetsOfAPartner
namespace TaxLaw.PropertyPartnerLaw
open Lean
open FirmPartner (Liabilities Deposit Contribution recognizedAtEntry movement inside contributedBasis invest)

/-- One disposition or contribution, all simultaneous changes netted only
    within that transaction. Ownership attribution under (c) is shown
    separately so an assumed liability is not counted twice. -/
def debt (q : Liabilities × Nat × Nat) :=
  ((movement q.1).toNat,(-movement q.1).toNat,min q.2.1 q.2.2)

theorem money_or_payment (q : Liabilities × Nat × Nat) (v : Nat × Nat × Nat) :
 some (debt q) = some v ↔
   (v.1 : Int) + q.1.shareBefore + q.1.firmAssumes =
      (v.2.1 : Int)+q.1.shareAfter+q.1.personalAssumes ∧
   (v.1=0 ∨ v.2.1=0) ∧ v.2.2=min q.2.1 q.2.2 := by
 rcases v with ⟨a,b,c⟩
 simp only [debt,movement,Option.some.injEq,Prod.mk.injEq];omega

def deposit (x : Deposit) :=
 if x.qualifyingContributionNoOtherException then some (invest x) else none

/-- A deemed cash gain from §752 is never a second §721(b) increase
    in the partnership's basis of the contributed property. -/
def EntryLaw (x : Deposit) (q : Contribution) :=
 x.qualifyingContributionNoOtherException ∧
 q.recognizedAtTransfer = (if x.investmentCompany351 then x.value - x.cost else 0) ∧
 q.insideCost = x.cost + q.recognizedAtTransfer ∧
 q.mortgageNetAssumedByOthers = -movement x.debt ∧
 (q.outsideCost : Int) + q.mortgageNetAssumedByOthers = x.money + (q.insideCost : Int) + q.moneyExcessGain ∧
 (q.outsideCost = 0 ∨ q.moneyExcessGain = 0)

theorem basis_after_funding (x : Deposit) (v : Contribution) :
 deposit x = some v ↔ EntryLaw x v := by
 rcases v with ⟨a,b,c,d,e⟩
 by_cases h:x.qualifyingContributionNoOtherException = true
 · simp [deposit,EntryLaw,invest,contributedBasis,inside,recognizedAtEntry,h];omega
 · simp [deposit,EntryLaw,h]

/-- §721(c) delegates authority, it does not itself tax every
    transfer with a foreign participant. Separate §367(d)(3) inquiry. -/
structure Authority where
 gainWouldEnterNonUSPersonIncome : Bool
 intangibleTransferred : Bool
 deriving Repr,FromJson,ToJson

def crossBorder (q : Authority) :=
 (q.gainWouldEnterNonUSPersonIncome,q.intangibleTransferred)
theorem regulatory_scope (q : Authority) (v : Bool × Bool) :
 some (crossBorder q)=some v ↔
    (v.1=true ↔ q.gainWouldEnterNonUSPersonIncome) ∧
    (v.2=true ↔ q.intangibleTransferred) := by
 rcases v with ⟨_,_⟩;simp [crossBorder];grind
end TaxLaw.PropertyPartnerLaw
