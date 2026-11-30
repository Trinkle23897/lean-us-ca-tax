import TaxLaw.DividendDeductionScreens

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Plan Judgments clause readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

-- The factors in §385(b) are nonexclusive. They supply evidence for
-- classification under the regulations, not a mechanical voting test.
inductive InstrumentParty where
  | issuer | investor | secretary
  deriving Repr, FromJson, ToJson, DecidableEq
inductive LoanPriority where
  | junior | equal | senior
  deriving Repr, FromJson, ToJson, DecidableEq
structure InstrumentIssue where
  party : InstrumentParty
  issuerDebtBPAtIssuance : Option Nat
  inconsistentTreatmentDisclosedOnHolderReturn : Bool
  regulationsRequireHolderConsistency : Bool
  unconditionalWrittenPromise : Bool
  specificSumDueOnDemandOrSpecifiedDate : Bool
  adequateConsiderationAndFixedInterest : Bool
  priority : LoanPriority
  outstandingDebt : Nat
  equity : Int
  convertible : Bool
  heldInProportionToStock : Bool
  deriving Repr, FromJson, ToJson
def holderReleased (s : InstrumentIssue) :=
  s.party == .investor && s.inconsistentTreatmentDisclosedOnHolderReturn &&
    !s.regulationsRequireHolderConsistency
def bindingCharacter (s : InstrumentIssue) :=
  if s.party == .secretary || holderReleased s then none
  else s.issuerDebtBPAtIssuance.filter (· ≤ 10000)
def promise385 (s : InstrumentIssue) :=
  s.unconditionalWrittenPromise && s.specificSumDueOnDemandOrSpecifiedDate &&
    s.adequateConsiderationAndFixedInterest
theorem government_independent (x : InstrumentIssue) :
    bindingCharacter {x with party := .secretary} = none := by simp [bindingCharacter]

def hybridDebt : InstrumentIssue :=
  ⟨.investor,some 6000,true,false,true,true,true,.junior,75000,100000,true,true⟩
theorem inconsistent_holder :
    bindingCharacter hybridDebt = none ∧
    bindingCharacter {hybridDebt with party := .issuer} = some 6000 ∧
    bindingCharacter {hybridDebt with inconsistentTreatmentDisclosedOnHolderReturn := false} = some 6000 ∧
    bindingCharacter {hybridDebt with regulationsRequireHolderConsistency := true} = some 6000 :=
  by decide +kernel

inductive CharacterCase where
  | debt385 (s : InstrumentIssue)
  deriving Repr, FromJson, ToJson
def issueCharacterPlan : CharacterCase → Plan Effect
  | .debt385 s =>
    let debt := (bindingCharacter s).getD 0
    let rule := instructionIf true
    let preference := match s.priority with
      | .junior => "Subordinate to another debt."
      | .equal => "Pari passu."
      | .senior => "Priority over another debt."
    ⟨"US:385",[
      rule "Treasury may classify all or part of an interest as stock or debt by regulation.",
      rule "Weigh the applicable regulatory factors in the particular factual setting.",
      rule (if promise385 s then "Written debt terms satisfy all listed elements." else "Missing a listed promise term."),
      rule preference,
      [clause (s.equity ≠ 0) False (.instruction s!"Debt to equity {s.outstandingDebt}/{s.equity}."),
       clause (s.equity = 0) False (.review "Determine the significance of zero equity.")],
      rule (if s.convertible then "Convertible into stock." else "No conversion right."),
      rule (if s.heldInProportionToStock then "Debt holdings track stock holdings." else "Holdings differ."),
      [clause (bindingCharacter s).isSome False (.instruction s!"Binding issue classification in basis points of debt {debt}, equity {10000-debt}."),
       clause (s.party = .secretary) False (.instruction "Determine characterization independently."),
       clause (s.party ≠ .secretary ∧ (bindingCharacter s).isNone) (holderReleased s)
         (.review "Establish the issuer's characterization at issue.")],
      instructionIf (holderReleased s) "Disclosure releases this holder from consistency with the issuer.",
      rule "The Secretary may require the information necessary to administer consistency."]⟩
abbrev debtCharacterRule := readPlan issueCharacterPlan
theorem debtCharacter_cases (k : String) (q : CharacterCase) (v : Judgments Effect) :
    resolve (debtCharacterRule k) q = some v ↔ permits (debtCharacterRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
