import TaxLaw.PropertyInterests
namespace TaxLaw.International
open Lean SourceReading

structure Transparency where
  derivesThroughUSFiscalTransparency : Bool
  itemOfInvestorThere : Bool
  treatyAddressesPartnership : Bool
  taxesDistributionThere : Bool
  ordinaryTreatyConditionsAndRegulationsMet : Bool
def denied894 (x : Transparency) :=
  x.derivesThroughUSFiscalTransparency && !x.itemOfInvestorThere &&
  !x.treatyAddressesPartnership && !x.taxesDistributionThere
def treatyAllowance (x : Transparency) :=
  if denied894 x then false else x.ordinaryTreatyConditionsAndRegulationsMet
def lookAtTreaty : Article "US:894" :=
  ⟨checked (fun _ => true) denied894 Transparency.ordinaryTreatyConditionsAndRegulationsMet
    (fun _ => false) treatyAllowance (by intros; rfl)⟩
theorem silence_not_enough (v : Transparency) (h : denied894 v = false) :
    treatyAllowance v ↔ v.ordinaryTreatyConditionsAndRegulationsMet := by simp [treatyAllowance,h]

structure ReserveBank where
  foreignCentralIssuerOrBIS : Bool
  ownsUnitedStatesObligationOrInstrumentality : Bool
  interestOnBankingDeposit : Bool
  commercialBankingOrActivity : Bool
  receipt : Nat
def coveredBank (x : ReserveBank) :=
  x.foreignCentralIssuerOrBIS &&
  (x.ownsUnitedStatesObligationOrInstrumentality || x.interestOnBankingDeposit)
def bankExcluded : Article "US:895" :=
  ⟨checked coveredBank ReserveBank.commercialBankingOrActivity ReserveBank.receipt (fun _ => 0)
    (fun x => if x.commercialBankingOrActivity then 0 else x.receipt) (by intros; rfl)⟩

-- The model asserts no actual proclamation or treaty. Windows
-- use chronological indices, supplied dates and covered classes.
structure Proclamation where
  firstDay : Nat
  lastDay : Nat
  declared : Nat
  rescinded : Option Nat
  findingAndClass : Bool
def stillApplies (v : Proclamation) := v.findingAndClass &&
     v.rescinded.all (fun d => v.firstDay ≤ d)
def sameYear (q : Proclamation) := stillApplies q && q.declared ≤ q.lastDay
def doubledCents (baseCents incomeBeforeExceptions : Nat) :=
  max baseCents (min (2*baseCents) (80*incomeBeforeExceptions))
def retaliation : Article "US:891" :=
  ⟨direct (fun v : Proclamation × Nat × Nat × Nat =>
     sameYear v.1 && [1,3,11,801,831,852,871,881].contains v.2.1)
    (fun v => doubledCents v.2.2.1 v.2.2.2)⟩
theorem base_not_reduced (b i : Nat) :
    b ≤ doubledCents b i ∧ doubledCents b i-b ≤ 80*i-b := by unfold doubledCents; omega
inductive Parity where | pre1967 | matchEffectiveRate
def reciprocity : Article "US:896" :=
  ⟨direct (fun x : Proclamation × Nat × Parity =>
     stillApplies x.1 && x.2.1+30 ≤ x.1.declared && x.1.declared < x.1.firstDay)
     (fun x => x.2.2)⟩

inductive CorporateInquiry where
  | insurance | engagement | rateAdjustment | credit | payment
def address885 : CorporateInquiry → String
  | .insurance => "US:842" | .engagement => "US:864/b"
  | .rateAdjustment => "US:896" | .credit => "US:906" | .payment => "US:1442"
def dependenciesF : Article "US:885" := ⟨direct (fun _ => true) address885⟩
end TaxLaw.International
