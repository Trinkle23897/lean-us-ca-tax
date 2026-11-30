import TaxLaw.MarketParticipants
namespace TaxLaw.RetailTransactionsLaw
open Lean
open Retail

/-- Other fees and the two registration requirements are determined
    independently. The retail sale is on behalf of this marketplace
    seller (including a related seller); the own-account and resale
    cases are used only for the registration-volume test. -/
structure Listing where
   platform : Platform
   throughOperatedMarketOnBehalfOfAnother : Bool
   retail : Bool
   consumerFeeWithinPart30 : Bool
   registeredOrMustRegisterForFee : Bool
   deriving Repr,ToJson,FromJson

def countsForRegistration (x : Listing) :=
   coveredPlatform x.platform && x.throughOperatedMarketOnBehalfOfAnother

def facilitatedRetail (x : Listing) := countsForRegistration x && x.retail

def acceptedError (x : Listing) :=
   facilitatedRetail x && relieved x.platform.facts

def registered (fee : Bool) (x : Listing) :=
   if fee then x.consumerFeeWithinPart30 && x.registeredOrMustRegisterForFee
   else x.platform.facts.registeredOrRequiredIndependently ||
     stateNexus x.platform.facts.nexus || x.platform.facts.nexus.registeredVoluntarily

inductive Responsible where
   | ordinaryLaw | platform | sellerAfter6046
   deriving Repr,ToJson,DecidableEq

def owes (fee : Bool) (x : Listing) :=
   if !facilitatedRetail x || !registered fee x then Responsible.ordinaryLaw
   else if acceptedError x then .sellerAfter6046 else .platform

theorem count_each_facilitated_sale (x : Listing) (v : Bool) :
   some (countsForRegistration x)=some v ↔
     (v ↔ coveredPlatform x.platform ∧ x.throughOperatedMarketOnBehalfOfAnother) := by
   simp [countsForRegistration];grind

theorem unrelated_seller_information (x : Listing) (v : Bool) :
   some (acceptedError x)=some v ↔
     (v ↔ countsForRegistration x ∧ x.retail ∧ x.platform.facts.saleOfUnrelatedSeller ∧
      x.platform.facts.sellerMisinformationCausedUnderpayment ∧
      x.platform.facts.departmentAcceptsShowingOfReasonableEffort) := by
   simp [acceptedError,facilitatedRetail,relieved];grind

theorem collection_role (isFee : Bool) (x : Listing) (r : Responsible) :
   some (owes isFee x)=some r ↔
      (r = .ordinaryLaw ↔ ¬facilitatedRetail x ∨ ¬registered isFee x) ∧
      (r = .sellerAfter6046 ↔ registered isFee x ∧ acceptedError x) ∧
      (r = .platform ↔ facilitatedRetail x ∧ registered isFee x ∧ ¬acceptedError x) := by
   cases r <;> simp [owes,acceptedError] <;> grind

def registerOutsideMarket (x : Bool × Bool × Bool) := x.1 && !x.2.1 && x.2.2

theorem own_retail_registrations (x : Bool × Bool × Bool) (v : Bool) :
   some (registerOutsideMarket x)=some v ↔ (v ↔ x.1 ∧ ¬x.2.1 ∧ x.2.2) := by
   simp [registerOutsideMarket];grind

/-- Use disjoint direct, related and facilitated transactions for
    each seller or platform. Input amounts include exempt sales. -/
def volumeBeforeAfter (x : Years × Nat) :=
   (x.1.prior.sum,x.1.beforeThisSale.sum,reaches x.1,reaches x.1 x.2)

theorem crossing_and_next_sale (x : Years × Nat) (v : Nat × Nat × Bool × Bool) :
   some (volumeBeforeAfter x)=some v ↔
   v.1=x.1.prior.own+x.1.prior.related+x.1.prior.throughMarketplace ∧
   v.2.1=x.1.beforeThisSale.own+x.1.beforeThisSale.related+x.1.beforeThisSale.throughMarketplace ∧
   (v.2.2.1 ↔ v.1>50000000 ∨ v.2.1>50000000) ∧
   (v.2.2.2 ↔ v.1>50000000 ∨ v.2.1+x.2>50000000) := by
   rcases v with ⟨_,_,_,_⟩
   simp [volumeBeforeAfter,Volume.sum,reaches,California.Sales.economicNexusCents]
   grind

def listing (unrelated error : Bool) : Listing :=
   ⟨{app with facts:={app.facts with
      saleOfUnrelatedSeller:=unrelated
      sellerMisinformationCausedUnderpayment:=error
      departmentAcceptsShowingOfReasonableEffort:=true}},
    true,true,true,true⟩

def splitSales (extra : Nat) : Years × Nat :=
   (⟨⟨0,0,0⟩,⟨10000000,5000000,35000000+extra⟩⟩,1)
end TaxLaw.RetailTransactionsLaw
