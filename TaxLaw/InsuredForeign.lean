import TaxLaw.ControlledForeign
namespace TaxLaw.Overseas
open Lean SourceReading Markets

-- §953(c) tests all US owners with a §958(a) interest,
-- including investors below the ordinary 10% threshold.
structure Issuer where
  usOwnersOfAnyStock : Equity
  insuredAndRelatedOwnersMax : Equity
  relatedGrossPart : Fraction
  electionECIWillingAndSecurityEffective : Bool
  meetsDomesticSubchapterL : Bool
  domesticElectionWaiverAndPaymentAssured : Bool
  issuingIncomeSubjectIfDomestic : Nat
  qualifiedExemptHomeRisks : Nat
def domesticTreatment (x : Issuer) :=
  insuranceAny x.usOwnersOfAnyStock && x.meetsDomesticSubchapterL &&
   x.domesticElectionWaiverAndPaymentAssured
def relatedRule (x : Issuer) :=
  insuranceAny x.usOwnersOfAnyStock &&
   meetsOne x.insuredAndRelatedOwnersMax (fun t => 5*t.owned ≥ t.total) &&
   x.relatedGrossPart.valid && 5*x.relatedGrossPart.owned ≥ x.relatedGrossPart.total &&
   !x.electionECIWillingAndSecurityEffective && !domesticTreatment x
def foreignInsurers : Article "US:953" :=
  ⟨direct (fun _ => true)
    (fun x => (domesticTreatment x,relatedRule x,
        if domesticTreatment x then 0 else x.issuingIncomeSubjectIfDomestic-x.qualifiedExemptHomeRisks))⟩
theorem separate_insurance (v : Issuer) (h : domesticTreatment v) :
    relatedRule v = false := by simp [relatedRule,h]

-- §954(c),(d),(e). Each input is a whole classified item.
-- Qualifying exception amounts are split out before these tests.
inductive ForeignBase where
  | passive (otherwiseInList afterActiveOrOtherExceptions : Bool)
  | buySell (relatedPartyOrAgency madeThere usedThere producedBySeller eligibleAgriculturalException : Bool)
  | services (enumeratedRelatedPerformance performedOutside sameProducerOrOfferException otherExcepted : Bool)
  | insuranceSubject
  | other
  deriving Repr, ToJson, FromJson
def basePart : ForeignBase → Bool
  | .passive p q => p && q
  | .buySell related produced used seller ag => related && !(produced || used || seller || ag)
  | .services typ outside producer ex => typ && outside && !(producer || ex)
  | .insuranceSubject => true | .other => false

structure BaseGroup where
  nature : ForeignBase
  gross : Nat
  allocableDeductions : Nat
  electionAndRateEstablished : Bool
  foreignTaxEffectiveNumerator : Nat
  rateDenominator : Nat
  deriving Repr, ToJson, FromJson
def highTax (p : BaseGroup) :=
  p.electionAndRateEstablished && p.rateDenominator > 0 &&
   1000*p.foreignTaxEffectiveNumerator > 189*p.rateDenominator
inductive Range where | deMinimis | usual | full
  deriving DecidableEq, Repr, ToJson
def bounds (income all : Nat) :=
  if 20*income < all && income < 1000000 then Range.deMinimis
  else if 10*income > 7*all then .full else .usual
def mode (items : List BaseGroup) :=
  bounds ((items.filter (fun a => basePart a.nature)).map (·.gross)).sum
     (items.map (·.gross)).sum
def subjectBase (r : Range) (p : BaseGroup) :=
  r != .deMinimis && (r == .full || basePart p.nature) && !highTax p
def netBase (xs : List BaseGroup) :=
  let k := mode xs
  (xs.map (fun x => if subjectBase k x then x.gross-x.allocableDeductions else 0)).sum
def baseCompanyIncome : Article "US:954" :=
  ⟨direct (fun v : List BaseGroup => v.all (fun a => a.allocableDeductions ≤ a.gross))
    (fun v => (mode v,netBase v))⟩
theorem threshold_equalities :
    bounds 49999 1000000 = .deMinimis ∧ bounds 50000 1000000 = .usual ∧
    bounds 700000 1000000 = .usual ∧ bounds 700001 1000000 = .full ∧
    bounds 1000000 50000000 = .usual ∧
    highTax ⟨.other,0,0,true,189,1000⟩ = false := by decide +kernel
end TaxLaw.Overseas
