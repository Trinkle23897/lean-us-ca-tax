import TaxLaw.CheckCaliforniaProcedure

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

/-- The tax, fee or assessment to which the record belongs. The authority
    administering it in 2025 is determined under RTC §§20 and 20.5. -/
inductive Account where
  | stateProperty | sales | motorFuel | useFuel | privateRail | insurance | income
  | cigarettes | alcohol | timber | energy | emergencyPhone | hazardous
  | waste | oil | storage | feeCollection | diesel | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive RequestKind where
  | redetermination | unitaryReassessment | nonunitaryReassessment | correctionOfAllocation
  | taxRefund | overpaymentCredit | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Signature where
  | claimant | authorizedRepresentative | other | absent
  deriving Repr, DecidableEq, ToJson, FromJson

def Signature.signed (s : Signature) := s == .claimant || s == .authorizedRepresentative
def signedFor (s : Signature) := s = .claimant ∨ s = .authorizedRepresentative
theorem signature_rule (s : Signature) : s.signed = true ↔ signedFor s := by simp [Signature.signed,signedFor]

structure WrittenClaim where
  account : Account
  kind : RequestKind
  inWriting : Bool
  identifiesSpecificGrounds : Bool
  signature : Signature
  /-- Each represented class member's written authorization and signature.
      An empty list denotes an individual claim. -/
  classMembers : List (Bool × Signature)
  deriving Repr, ToJson, FromJson

inductive ClaimForm where
  | meetsThisSectionsForm | supplementClaimBeforeRelyingOnThisSection
  deriving Repr, DecidableEq, ToJson

def qualifiedSignatures (p : Account) (x : WrittenClaim) : Bool :=
  if x.classMembers.isEmpty then p != .income || x.signature.signed
  else if p == .income || p == .sales then x.classMembers.all (fun (a,s) => a && s.signed)
  else true

def signaturesLaw (p : Account) (x : WrittenClaim) : Prop :=
  (p = .income → x.classMembers = [] → signedFor x.signature) ∧
    ((p = .sales ∨ p = .income) → ∀ m ∈ x.classMembers, m.1 = true ∧ signedFor m.2)

theorem signatures_agree (p : Account) (x : WrittenClaim) :
    qualifiedSignatures p x = true ↔ signaturesLaw p x := by
  unfold qualifiedSignatures signaturesLaw
  by_cases h : x.classMembers = []
  · simp [h,signature_rule]; grind
  · simp [h,signature_rule,List.all_eq_true]; grind

def claimRun (p : Account) (x : WrittenClaim) : Outcome ClaimForm :=
  let relevant := x.kind == .taxRefund || (p != .income && x.kind == .overpaymentCredit)
  let good := x.inWriting && x.identifiesSpecificGrounds && qualifiedSignatures p x
  resolveCases (relevant && x.account == p) (!good)
    .meetsThisSectionsForm .supplementClaimBeforeRelyingOnThisSection

def claimLaw (p : Account) (x : WrittenClaim) : Outcome ClaimForm → Prop :=
  legalCases (x.account = p ∧ (x.kind = .taxRefund ∨ (x.kind = .overpaymentCredit ∧ p ≠ .income)))
    (¬(x.inWriting ∧ x.identifiesSpecificGrounds ∧ signaturesLaw p x))
    .meetsThisSectionsForm .supplementClaimBeforeRelyingOnThisSection

theorem claim_agrees (p : Account) (x : WrittenClaim) (y : Outcome ClaimForm) :
    claimRun p x = y ↔ claimLaw p x y := by
  apply cases_agree
  · simp; grind
  · have h := signatures_agree p x
    simp; grind

def claim (p : Account) : Rule :=
  rule (claimLaw p) (claimRun p) (claim_agrees p) ⟨p,.taxRefund,true,true,.claimant,[]⟩

structure Petition where
  account : Account
  kind : RequestKind
  written : Bool
  specificGrounds : Bool
  /-- Signed count from the proposed amendment day to the disposition day.
      None means no order or decision issued through the amendment day. -/
  daysUntilOrderOrDecision : Option Int
  deriving Repr, ToJson, FromJson

structure PetitionRights where
  writingAndSpecificGroundsPresent : Bool
  mayAmendToAddGrounds : Bool
  deriving Repr, DecidableEq, ToJson

def petitionRun (p : Account) (x : Petition) : Outcome PetitionRights :=
  if x.account != p || x.kind != .redetermination then .outside
  else .ordinary ⟨x.written && x.specificGrounds, x.daysUntilOrderOrDecision.all (· > 0)⟩

def petitionLaw (p : Account) (x : Petition) : Outcome PetitionRights → Prop
  | .outside => x.account ≠ p ∨ x.kind ≠ .redetermination
  | .ordinary a => x.kind = .redetermination ∧ x.account = p ∧
      (a.writingAndSpecificGroundsPresent ↔ x.written ∧ x.specificGrounds) ∧
      (a.mayAmendToAddGrounds ↔ ∀ d, x.daysUntilOrderOrDecision = some d → 0 < d)
  | _ => False

theorem petition_agrees (p : Account) (x : Petition) (y : Outcome PetitionRights) :
    petitionRun p x = y ↔ petitionLaw p x y := by
  cases y with
  | ordinary a =>
    cases a
    cases h : x.daysUntilOrderOrDecision <;> simp [petitionRun,petitionLaw,h] <;> grind
  | outside | special _ | needs _ => simp [petitionRun,petitionLaw] <;> grind

def petition (p : Account) : Rule :=
  rule (petitionLaw p) (petitionRun p) (petition_agrees p) ⟨p,.redetermination,true,true,some 1⟩

structure BoardPetition where
  kind : RequestKind
  written : Bool
  specificCorrectionOrAdjustmentGrounds : Bool
  deliveredToSacramentoHeadquarters : Bool
  contestsTotalUnitaryValue : Bool
  deriving Repr, ToJson, FromJson

inductive BoardResponse where
  | statutoryFormMet
  | submitWrittenSpecificGroundsAtSacramentoHeadquarters
  | submitWrittenSpecificAllocationGroundsExcludingTotalUnitaryValue
  deriving Repr, DecidableEq, ToJson

def boardPetitionRun (allocation : Bool) (x : BoardPetition) : Outcome BoardResponse :=
  let here := if allocation then x.kind == .correctionOfAllocation
    else x.kind == .unitaryReassessment || x.kind == .nonunitaryReassessment
  let defect := !x.written || !x.specificCorrectionOrAdjustmentGrounds ||
    (if allocation then x.contestsTotalUnitaryValue else !x.deliveredToSacramentoHeadquarters)
  resolveCases here defect .statutoryFormMet
    (if allocation then .submitWrittenSpecificAllocationGroundsExcludingTotalUnitaryValue
     else .submitWrittenSpecificGroundsAtSacramentoHeadquarters)

def boardPetitionLaw (allocation : Bool) (x : BoardPetition) : Outcome BoardResponse → Prop :=
  match allocation with
  | true => legalCases (x.kind = .correctionOfAllocation)
      (¬(x.written ∧ x.specificCorrectionOrAdjustmentGrounds ∧ ¬x.contestsTotalUnitaryValue))
      .statutoryFormMet .submitWrittenSpecificAllocationGroundsExcludingTotalUnitaryValue
  | false => legalCases (x.kind = .unitaryReassessment ∨ x.kind = .nonunitaryReassessment)
      (¬(x.written ∧ x.specificCorrectionOrAdjustmentGrounds ∧ x.deliveredToSacramentoHeadquarters))
      .statutoryFormMet .submitWrittenSpecificGroundsAtSacramentoHeadquarters

theorem board_petition_agrees (allocation : Bool) (x : BoardPetition) (y : Outcome BoardResponse) :
    boardPetitionRun allocation x = y ↔ boardPetitionLaw allocation x y := by
  cases allocation <;> apply cases_agree <;> simp <;> grind

def boardPetition (allocation : Bool) : Rule :=
  rule (boardPetitionLaw allocation) (boardPetitionRun allocation) (board_petition_agrees allocation)
    ⟨if allocation then .correctionOfAllocation else .unitaryReassessment,true,true,true,false⟩

theorem filing_limits :
    petitionRun .oil ⟨.oil,.redetermination,true,false,some 0⟩ = .ordinary ⟨false,false⟩ ∧
    petitionRun .sales ⟨.oil,.redetermination,true,true,none⟩ = .outside ∧
    claimRun .sales ⟨.sales,.taxRefund,true,true,.claimant,[(true,.claimant),(false,.claimant)]⟩ =
      .special .supplementClaimBeforeRelyingOnThisSection ∧
    claimRun .income ⟨.income,.taxRefund,true,true,.authorizedRepresentative,[]⟩ =
      .ordinary .meetsThisSectionsForm := by decide +kernel

end TaxLaw.CheckCalifornia
