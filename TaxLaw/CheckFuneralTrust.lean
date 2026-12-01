import TaxLaw.FuneralInterestTax
import TaxLaw.CheckAlternatives

namespace TaxLaw.CheckFuneralTrust
open Lean FiduciaryLaw StatutoryCheck

inductive Query where
  | tax (income : QFTIncome)
  | cancel (trust : Funeral) (refundToPurchaserOnCancellation : Bool)
      (propertyBasisBeforePayment : Option Nat)
  | reporting (oneTrustee terminatedDuringYear consistentWithTreasury : Bool)
  deriving Repr, FromJson, ToJson

inductive Effect where
  | separateShares (tax : EachBuyer)
  | deemedPurchaserOwnedNoStateElection
  | refunded (gainOrLoss : Int) (purchaserBasis : Option Nat)
  | mayPrescribeSimplifiedReporting
  deriving Repr, ToJson, DecidableEq

def missing : Outcome Effect := .needs "Provide a separate tax base for each beneficiary's interest."
def numbering : Outcome Effect :=
  .needs "Resolve the state reference to former 685(d) before applying the federal cancellation rule."
def buyerStatus : Outcome Effect :=
  .needs "The contract meets 685(b)(1). Establish the refund treatment outside an electing qualified funeral trust."

def shares (y : EachBuyer) : Outcome Effect := .ordinary (.separateShares y)

def Taxed (x : QFTIncome) (v : EachBuyer) : Prop :=
  FuneralContract x.qualified ∧ x.qualified.federalElectionInForce ∧
  x.bothBasesPerInterest ≠ [] ∧ ¬v.permitSubpartsBCDE ∧ v.exemptUS = 0 ∧
  v.personalCreditHere = 0 ∧ v.federalRegular = (x.bothBasesPerInterest.map usInterest).sum ∧
  v.stateRegular = (x.bothBasesPerInterest.map localInterest).sum

def cancel (ca : Bool) (result : Int × Option Nat) : Outcome Effect :=
  if ca then numbering else .special (.refunded result.1 result.2)

def run (ca : Bool) : Query → Outcome Effect
  | .tax x => match funeralChoice x.qualified with
    | .outside => .outside
    | .buyerNoSeparateChoice => if ca then .special .deemedPurchaserOwnedNoStateElection else .outside
    | .qftBoth => liftAnswer (taxEach x) shares missing
  | .cancel trust paid b =>
    if !paid || !trust.contractWithFuneralTrade then .outside
    else if funeralChoice trust = .qftBoth then
      liftAnswer (buyerOnCancellation (true,b)) (cancel ca) .outside
    else buyerStatus
  | .reporting single ended consistent =>
    let allowed := if ca then single && consistent else single || ended
    if allowed then .ordinary .mayPrescribeSimplifiedReporting else .outside

def Law (ca : Bool) (q : Query) (v : Outcome Effect) : Prop :=
  match q with
  | .tax x =>
    let ok := FuneralContract x.qualified
    let chose := x.qualified.federalElectionInForce
    ((¬ok ∨ (¬ca ∧ ¬chose)) ∧ v = .outside) ∨
    (ok ∧ ca ∧ ¬chose ∧ v = .special .deemedPurchaserOwnedNoStateElection) ∨
    (ok ∧ chose ∧ liftLaw (Taxed x) shares missing v)
  | .cancel trust paid b =>
    ((¬trust.contractWithFuneralTrade ∨ ¬paid) ∧ v = .outside) ∨
    (trust.contractWithFuneralTrade ∧ paid ∧
      (((¬FuneralContract trust ∨ ¬trust.federalElectionInForce) ∧ v = buyerStatus) ∨
       (FuneralContract trust ∧ trust.federalElectionInForce ∧
         ((ca ∧ v = numbering) ∨ (¬ca ∧ v = .special (.refunded 0 b))))))
  | .reporting single ended consistent =>
    let allows := (ca ∧ single ∧ consistent) ∨ (¬ca ∧ (single ∨ ended))
    (allows ∧ v = .ordinary .mayPrescribeSimplifiedReporting) ∨ (¬allows ∧ v = .outside)

theorem agrees (ca : Bool) (q : Query) (v) : run ca q = v ↔ Law ca q v := by
  cases q
  case tax x =>
    have t : liftAnswer (taxEach x) shares missing = v ↔ liftLaw (Taxed x) shares missing v :=
      lift_agrees _ _ _ _ _ (each_beneficiary_is_separate x)
    have p := (election_and_sixty_days x.qualified (funeralChoice x.qualified)).1 rfl
    simp only [Law,run,← t]
    cases h : funeralChoice x.qualified <;> simp only [h] at p <;> grind
  case cancel trust paid b =>
    have qualified := election_and_sixty_days trust .qftBoth
    simp at qualified
    simp [run,Law,liftAnswer,buyerOnCancellation,cancel]
    grind
  case reporting single ended consistent => cases ca <;> simp [Law,run] <;> grind

def funeral (ca : Bool) := rule (Law ca) (run ca) (agrees ca) (.tax twoContracts)

theorem cancellation_but_different_numbering :
    let trust := twoContracts.qualified
    run false (.cancel trust true (some 7250)) = .special (.refunded 0 (some 7250)) ∧
    run true (.cancel trust true (some 7250)) = numbering ∧
    run false (.cancel {trust with federalElectionInForce := false} true (some 7250)) = buyerStatus := by
  decide +kernel

end TaxLaw.CheckFuneralTrust
