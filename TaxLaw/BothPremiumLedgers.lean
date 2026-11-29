import TaxLaw.AgeOnInsuranceDistribution
namespace TaxLaw.DefinitionLaw
open Lean
structure Partial where
  contract : Lifetime
  resident : WorkingHolder
  timing : Taking
  funds : Distribution
  amount : Payment
  beforeAnnuityAndBothStatusesAlreadyEffectiveBeforePayment : Bool
  noAggregationLoansBenefitReductionOrCompetingRule : Bool
  identicalBasisAndHistoryThroughPaymentEstablished : Bool
  deriving Repr,ToJson,FromJson
def simpleWithdrawal (x : Partial) :=
 x.contract.contract==.localLife && x.contract.issued.year>1996 &&
 x.contract.issued.stamp≤x.timing.paid.stamp && applicableDate x.timing &&
 x.resident.yearEndAge+x.timing.born.year==2025 &&
 x.contract.historyToRelevantDate.getLast?.any (fun s =>
           s.cashSurrender==x.amount.cashBeforeIgnoringSurrenderCharge) &&
 x.beforeAnnuityAndBothStatusesAlreadyEffectiveBeforePayment && x.noAggregationLoansBenefitReductionOrCompetingRule &&
 x.identicalBasisAndHistoryThroughPaymentEstablished && grounds x.funds
def additions (x : Partial) (t : Conform.TestedPolicy) (us ca : Ordered) : Additions :=
 ⟨us.taxable,ca.taxable,surcharge false x.timing t.modifiedEndowment us.taxable,
   surcharge true x.timing t.modifiedEndowment ca.taxable⟩
structure PairedPolicy where
 contract : Conform.TestedPolicy
 us : Ordered
 ca : Ordered
 bill : Additions
 deriving Repr,DecidableEq,ToJson
def paymentAndBasis (x : Partial) : Option PairedPolicy := do
 if !simpleWithdrawal x then none else
   let policy ← lifeAt x.contract
   if !policy.qualifies then none else
     let us ← apply72 (isCharge x.funds) policy.modifiedEndowment x.amount
     let ca ← apply72 false policy.modifiedEndowment x.amount
     some ⟨policy,us,ca,additions x policy us ca⟩
def PartialCorrect (x : Partial) (r : PairedPolicy) :=
 simpleWithdrawal x ∧ MustCount x.contract r.contract ∧ r.contract.qualifies ∧
 Allocated (isCharge x.funds) r.contract.modifiedEndowment x.amount r.us ∧
 Allocated false r.contract.modifiedEndowment x.amount r.ca ∧ r.bill=additions x r.contract r.us r.ca
theorem partial_receipt (x : Partial) (r : PairedPolicy) :
 paymentAndBasis x=some r ↔ PartialCorrect x r := by
 simp only [PartialCorrect,←required_times,←income_or_cost_first]
 cases r
 cases h:simpleWithdrawal x <;>simp [paymentAndBasis,h]
 cases k:lifeAt x.contract <;>simp
 rename_i p
 cases c:p.qualifies <;>simp [Option.bind_eq_some_iff] <;>grind
def takePolicy (paid day : Nat) (charge : Bool) : Partial :=
 let t:=testedLife paid
 let s : Conform.Snapshot:= ⟨58,6,140000,120000,paid,150000,120000,300000,paid,110000⟩
 let policy:={t with historyToRelevantDate:=[s]}
 let funds := if charge then Distribution.lifeValueChargeForRider regularCare true else .partialCash
 ⟨policy,⟨59,100000,true⟩,whenTaken day,funds,⟨140000,paid,if charge then 1200 else 8400⟩,true,true,true⟩
end TaxLaw.DefinitionLaw
