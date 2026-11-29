import TaxLaw.TrustInterestClasses
namespace TaxLaw.FiduciaryLaw
open Lean
open TrustIncome (InterestTax)

/-- Amounts carried by each K-1 and the remaining liabilities of
    the trust or estate. Distribution is to a single beneficiary. -/
structure Transfer where
  choice : Choice65
  us : InterestShare
  ca : InterestShare
  retained : InterestTax
  deriving DecidableEq, Repr, ToJson

def transfer (x : InterestReturn) : Option Transfer :=
  (testPayment (electionFrom x)).bind fun m =>
    (splitInterest false x m).bind fun a =>
      (splitInterest true x m).map fun b =>
        ⟨m, a, b, TrustIncome.interestTax x.account a.taxableRetained b.taxableRetained⟩

def CouponBalance (x : InterestReturn) (v : Transfer) :=
  ToPrior (electionFrom x) v.choice ∧
  DistributionsAndRemainders false x v.choice v.us ∧
  DistributionsAndRemainders true x v.choice v.ca ∧
  TrustIncome.interestTax x.account v.us.taxableRetained v.ca.taxableRetained = v.retained

theorem applied_to_both_k1 (x : InterestReturn) (v : Transfer) :
    transfer x = some v ↔ CouponBalance x v := by
  obtain ⟨m,a,b,tax⟩ := v
  simp [transfer, CouponBalance, Option.bind_eq_some_iff, Option.map_eq_some_iff,
        limit_for_both_years, result_never_duplicated]
  constructor
  · rintro ⟨_,h,_,us,_,ca,rfl,rfl,rfl,kept⟩
    exact ⟨h,us,ca,kept⟩
  · rintro ⟨h,us,ca,kept⟩
    exact ⟨m,h,a,us,b,ca,rfl,rfl,rfl,kept⟩

def stateItem (x : InterestReturn) (v : Transfer) : K1Item :=
  ⟨!x.beneficiaryResident, 0, v.ca.passed.taxableK1, 0, 0⟩

/-- No California business situs. Portfolio interest follows the
    recipient's domicile. Nonresidents also need the worldwide base
    for the California rate. The K-1 adjustment changes that base. -/
def receiver (x : InterestReturn) (v : Transfer) : Personal.Input :=
  let h := {California.Examples.worker with
    wages := x.beneficiaryWages, taxableInterest := v.us.passed.taxableK1,
    taxExemptInterest := v.us.passed.exemptShare}
  let loc := if x.beneficiaryResident then California.Residence.resident
             else .nonresident ⟨x.wagesSourcedHere, 0⟩
  let p := ResidencyFlow.blank h loc
  let ca := p.base.california
  let delta := (v.ca.passed.taxableK1 : Int) - v.us.passed.taxableK1
  {p with base := {p.base with
    california := {ca with adjustments := Personal.supportAdjustment ca.adjustments delta}}}

def localWages (x : InterestReturn) :=
  if x.beneficiaryResident then x.beneficiaryWages else x.wagesSourcedHere

theorem portfolio_follows_domicile (x : InterestReturn) (v : Transfer) :
    (k1OnState (stateItem x v)).1 =
      (if x.beneficiaryResident then (v.ca.passed.taxableK1 : Int) else 0) := by
  cases h : x.beneficiaryResident <;> simp [k1OnState, stateItem, h]

def receivedInFull (x : InterestReturn) (v : Transfer) (r : Personal.Output) :=
  r.federal.line.agi = (x.beneficiaryWages:Int) + v.us.passed.taxableK1 ∧
  r.california.worldAGI = (x.beneficiaryWages:Int) + v.ca.passed.taxableK1 ∧
  r.california.source.agi = (localWages x:Int) + (k1OnState (stateItem x v)).1

instance (x : InterestReturn) (v : Transfer) (r : Personal.Output) :
    Decidable (receivedInFull x v r) := by unfold receivedInFull; infer_instance
end TaxLaw.FiduciaryLaw
