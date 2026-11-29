import TaxLaw.RefundAdministration
import TaxLaw.ContributedCredit
namespace TaxLaw.ConstructionLaw
open Lean
open California (Date)
inductive Contributor where
 | own | partnership | shareholderSCorp | interestInLlcTaxedAsPartnership
 deriving DecidableEq,Repr,ToJson,FromJson
inductive Donee where
 | state | local | designatedNonprofit | other
 deriving DecidableEq,Repr,ToJson,FromJson
structure Habitat where
 donor : Contributor
 donee : Donee
 property37002 : Bool
 acceptedByWCBUnderDivision28 : Bool
 given : Date
 approvedFMV : Nat
 interestOnGiftBP : Nat
 deriving Repr,ToJson,FromJson

def validInterest (corp : Bool) (x : Habitat) :=
  x.interestOnGiftBP ≤ 10000 && (x.donor != .own || x.interestOnGiftBP == 10000) &&
  !(corp && x.donor == .interestInLlcTaxedAsPartnership)
/-- The separate LLC phrase occurs only in part 10. A corporate
    claimant under the partnership definition may file as such once
    the applicable §23038 classification is separately established. -/
def exclusive (corp : Bool) (x : Habitat) : Option Incentives.Allowed :=
 if validInterest corp x && x.donee != .other && x.property37002 &&
    x.acceptedByWCBUnderDivision28 && x.given.valid && Incentives.heritageOpen x.given.stamp then
     some (Incentives.heritage ⟨x.given,true,x.approvedFMV,x.interestOnGiftBP⟩)
 else none
theorem preservation (corp : Bool) (x : Habitat) (v : Incentives.Allowed) :
   exclusive corp x=some v ↔ validInterest corp x ∧ x.donee≠.other ∧
   x.property37002 ∧ x.acceptedByWCBUnderDivision28 ∧ x.given.valid ∧
   ((20000101≤x.given.stamp ∧ x.given.stamp≤20080630) ∨
    (20100101≤x.given.stamp ∧ x.given.stamp≤20200630) ∨
    (20210101≤x.given.stamp ∧ x.given.stamp≤20260630)) ∧
   v.earned=(55*x.interestOnGiftBP*x.approvedFMV+500000)/1000000 ∧
   v.normalCarryYears=some (if x.given.year<2015 then 8 else 15) ∧
   v.noOtherLocalBenefit ∧ v.reductionOfDeductibleCosts=0 := by
   cases v; simp [exclusive,Incentives.heritageOpen,Incentives.heritage,Incentives.grant,DRD.ratio];grind

/-- Headroom accounts for previous credits. Heritage can use the
    space below TMT, but not reduce minimum franchise tax. -/
structure LandHeadroom where
  priorMinimumCreditAlreadyAllowed : Bool
  remainingTaxAfterPriorUses : Nat
  applicableMinimumFranchiseTax : Nat
  heritageAvailable : Nat
  remainingBusinessCreditCapacity : Nat
  deriving Repr,ToJson,FromJson

def useHeritage (company : Bool) (p : LandHeadroom) : Option Nat :=
 if p.priorMinimumCreditAlreadyAllowed then
   some (min p.remainingBusinessCreditCapacity
     (Conform.heritage company true p.remainingTaxAfterPriorUses
      p.applicableMinimumFranchiseTax p.heritageAvailable))
 else none
theorem below_tmt (company : Bool) (p : LandHeadroom) (v : Nat) :
  useHeritage company p=some v ↔ p.priorMinimumCreditAlreadyAllowed ∧
  let floor := if company then p.applicableMinimumFranchiseTax else 0
  v≤p.remainingTaxAfterPriorUses-floor ∧ v≤p.heritageAvailable ∧ v≤p.remainingBusinessCreditCapacity ∧
  (v=p.heritageAvailable ∨ v=p.remainingBusinessCreditCapacity ∨ v+floor≥p.remainingTaxAfterPriorUses) := by
  cases company <;> simp [useHeritage,Conform.heritage] <;> grind
end TaxLaw.ConstructionLaw
