import TaxLaw.WhoCanChooseS
namespace TaxLaw.SubSLaw
open Lean
structure Director where
 bank581OrDepositoryHoldingCompany : Bool
 holdsToServeUnderLaw : Bool
 repurchaseAgreementWithIssuerOrControl368c : Bool
 mustSellAtOriginalPriceUponLeaving : Bool
 distribution : Nat
 inFullOrPartExchange : Bool
 deriving Repr,FromJson,ToJson
def restrictedStock (x : Director) :=
 x.bank581OrDepositoryHoldingCompany && x.holdsToServeUnderLaw &&
 x.repurchaseAgreementWithIssuerOrControl368c && x.mustSellAtOriginalPriceUponLeaving
def bankPayout (x : Director) :=
 let n:=if restrictedStock x && !x.inFullOrPartExchange then x.distribution else 0
 (restrictedStock x,n,n)
theorem deduction_and_inclusion (x : Director) (v : Bool × Nat × Nat) :
 some (bankPayout x)=some v ↔
 (v.1=true ↔ x.bank581OrDepositoryHoldingCompany ∧ x.holdsToServeUnderLaw ∧
    x.repurchaseAgreementWithIssuerOrControl368c ∧ x.mustSellAtOriginalPriceUponLeaving) ∧
 v.2.1=v.2.2 ∧ v.2.1=(if v.1 ∧ ¬x.inFullOrPartExchange then x.distribution else 0) := by
 rcases v with ⟨e,a,b⟩
 simp [bankPayout,restrictedStock];grind
structure ReserveChange where
 bank : Bool
 reserve585or593 : Bool
 firstElectionYearChange : Bool
 electPriorYear : Bool
 adjustment481 : Int
 deriving Repr,FromJson,ToJson
def accelerate481 (x : ReserveChange) :=
 let allowed:=x.bank && x.reserve585or593 && x.firstElectionYearChange
 (allowed,if allowed && x.electPriorYear then x.adjustment481 else 0)
theorem year_before_s (x : ReserveChange) (v : Bool × Int) :
 some (accelerate481 x)=some v ↔
 (v.1=true ↔ x.bank ∧ x.reserve585or593 ∧ x.firstElectionYearChange) ∧
 v.2=(if v.1 ∧ x.electPriorYear then x.adjustment481 else 0) := by
 rcases v with ⟨a,b⟩
 simp [accelerate481];grind
-- The excluded class consists of voting differences only.
-- Organization classifications refer to the indicated provisions.
structure CharityHolder where
 plan401 : Bool
 charity501c3 : Bool
 exempt501a : Bool
 state17631 : Bool
 state23701d : Bool
 state23701 : Bool
 deriving Repr,FromJson,ToJson
def organization (ca : Bool) (x : CharityHolder) :=
 if ca then (x.plan401 || x.state17631 || x.state23701d) && (x.state17631 || x.state23701)
 else (x.plan401 || x.charity501c3) && x.exempt501a
theorem state_references (ca : Bool) (x : CharityHolder) (v : Bool) :
 some (organization ca x)=some v ↔
 (v=true ↔ (ca ∧ (x.plan401 ∨ x.state17631 ∨ x.state23701d) ∧ (x.state17631 ∨ x.state23701)) ∨
            (¬ca ∧ (x.plan401 ∨ x.charity501c3) ∧ x.exempt501a)) := by
 cases ca <;>cases v <;>simp [organization] <;>grind
end TaxLaw.SubSLaw
