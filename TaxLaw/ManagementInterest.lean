import TaxLaw.DeferredToNewShares
namespace TaxLaw.StockExclusionLaw
open Lean
inductive Owner where
 | directOrPartnership | ordinaryCorporation | sCorporation | pficWithQEF
 deriving DecidableEq,Repr,ToJson,FromJson
structure Buyer where
 taxableAtFMV : Bool
 relatedToBusinessOrProviderImmediatelyBefore : Bool
 transfer1061d : Bool
 hasProvidesOrAnticipatesServicesIncludingLowerTiers : Bool
 deriving Repr,ToJson,FromJson
def exceptedPurchase (b : Buyer) :=
 b.taxableAtFMV && !b.relatedToBusinessOrProviderImmediatelyBefore &&
    !b.transfer1061d && !b.hasProvidesOrAnticipatesServicesIncludingLowerTiers

inductive Underlying where
 | security | commodity | realtyForRentOrInvestment | cashAndEquivalent | derivativeOfThese
 | partnershipPortion (specified : Markets.Fraction)
 | other
 deriving Repr,ToJson,FromJson
def fractionOf : Underlying → Option (Nat × Nat)
 | .partnershipPortion f=>if f.valid then some (f.owned,f.total) else none
 | .other=>some (0,1)
 | _=>some (1,1)
def Specifies (q : Underlying) (v : Nat × Nat) :=
 0<v.2 ∧ v.1≤v.2 ∧
 match q with
 | .partnershipPortion q=> v=(q.owned,q.total)
 | .other=> v=(0,1)
 | _=>v=(1,1)
theorem specified_part (q : Underlying) (v : Nat × Nat) :
 fractionOf q=some v ↔ Specifies q v := by
 cases q <;>simp [fractionOf,Specifies,Markets.Fraction.valid] <;>grind

/-- Split out capital-interest gains under 26 CFR §1.1061-3(c)
    first. API status is retained on later transfers unless an
    exception applies to the recipient and portion tested. -/
structure Service where
 heldAnyTime : Bool
 continuingAPI : Bool
 substantialConnectionSelfOrRelated : Bool
 regularContinuousSubstantial : Bool
 raisesOrReturns : Bool
 investmentDispositionIdentificationOrDevelopment : Bool
 specifiedAssetsVerified : Bool
 servesOnlyOtherNonATBEmployer : Bool
 owner : Owner
 commensurateCapitalOrTaxed83PortionMeetingRegulations : Bool
 bought : Option Buyer
 election83b : Bool
 deriving Repr,ToJson,FromJson
def atb (q : Service) :=
 q.regularContinuousSubstantial && q.raisesOrReturns &&
  q.investmentDispositionIdentificationOrDevelopment && q.specifiedAssetsVerified
def exceptedPart (q : Service) :=
 q.servesOnlyOtherNonATBEmployer || q.owner==.ordinaryCorporation ||
   q.commensurateCapitalOrTaxed83PortionMeetingRegulations || q.bought.any exceptedPurchase
def api (q : Service) :=
 q.heldAnyTime && (q.continuingAPI || q.substantialConnectionSelfOrRelated && atb q) && !exceptedPart q
def Applies (q : Service) :=
 q.heldAnyTime ∧ (q.continuingAPI ∨ q.substantialConnectionSelfOrRelated ∧
    q.regularContinuousSubstantial ∧ q.raisesOrReturns ∧
       q.investmentDispositionIdentificationOrDevelopment ∧ q.specifiedAssetsVerified) ∧
 ¬q.servesOnlyOtherNonATBEmployer ∧ q.owner≠.ordinaryCorporation ∧
 ¬q.commensurateCapitalOrTaxed83PortionMeetingRegulations ∧ ¬q.bought.any exceptedPurchase
theorem status_despite_election (q : Service) (v : Bool) :
 some (api q)=some v ↔ (v=true ↔ Applies q) := by
 cases v <;>simp [api,atb,exceptedPart,Applies,and_assoc] <;>grind
theorem election_independent (q : Service) (b : Bool) :
 api {q with election83b:=b}=api q := rfl
def separateTreatment (b : Buyer) := (true,!exceptedPurchase b)
theorem seller_still_holds (b : Buyer) (v : Bool × Bool) :
 some (separateTreatment b)=some v ↔ v.1 ∧
 (v.2=false ↔ b.taxableAtFMV ∧ ¬b.relatedToBusinessOrProviderImmediatelyBefore ∧
      ¬b.transfer1061d ∧ ¬b.hasProvidesOrAnticipatesServicesIncludingLowerTiers) := by
 cases v;simp [separateTreatment,exceptedPurchase];grind
def manager : Service := ⟨true,false,true,true,true,true,true,false,.directOrPartnership,false,none,true⟩
end TaxLaw.StockExclusionLaw
