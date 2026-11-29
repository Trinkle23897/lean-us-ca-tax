import TaxLaw.SelectedStateBasis
import TaxLaw.AffordableHousing
namespace TaxLaw.ExchangeGainLaw
open Lean
open Disposition (HousingParty Documentation Project)
deriving instance DecidableEq, Repr, ToJson, FromJson for HousingParty,Documentation
/-- The referenced corporate law, nonprofit charter and agency
    powers are separate findings. §(e)(6) defines a term, without
    itself adding that term to (a)'s list of permissible buyers. -/
inductive BuyerTests where
 | tenantGroup (entity : Bool)
 | representative (localNonprofitOrApprovedRegion acquisitionPurpose : Bool) (tenants : Markets.Fraction)
 | nonprofit (div2 purpose broadBoard service : Bool) (communityBoard : Markets.Fraction)
 | publicOffice (listed authorized : Bool)
 | regionalOrganization (charity multiArea principalPurpose : Bool)
 | regionalAgency (multiArea authorized : Bool)
 | profit (individualOrAtLeastTwoOrganizedUnderListedLaw businessForProfit : Bool)
 | resident (lawfullyInUnit low50079dot5 veryLow50105 project17058 project23610dot5 : Bool)
 deriving Repr,ToJson,FromJson
def definedAs (company : Bool) : BuyerTests → Bool
 | .tenantGroup t=>t
 | .representative o a f=>o && a && f.valid && f.majority
 | .nonprofit c p b s f=>c && p && b && s && f.valid && f.majority
 | .publicOffice l a | .regionalAgency l a | .profit l a=>l && a
 | .regionalOrganization c m p=>c && m && p
 | .resident l i j a b=>l && (i || j) && (if company then b else a)
def Defined (company : Bool) : BuyerTests → Prop
 | .tenantGroup t=>t
 | .representative o a f=>o ∧ a ∧ f.valid ∧ 2*f.owned>f.total
 | .nonprofit c p b s f=>c ∧ p ∧ b ∧ s ∧ f.valid ∧ 2*f.owned>f.total
 | .publicOffice l a | .regionalAgency l a | .profit l a=>l ∧ a
 | .regionalOrganization c m p=>c ∧ m ∧ p
 | .resident l i j a b=>l ∧ (i ∨ j) ∧ (company → b) ∧ (¬company → a)
theorem enumerated_people (company : Bool) (p : BuyerTests) (v : Bool) :
 some (definedAs company p)=some v ↔ (v=true ↔ Defined company p) := by
 cases p <;> simp [definedAs,Defined,Markets.Fraction.majority] <;>grind
def papers (q : Bool × HousingParty) := if q.1 then Disposition.certificates q.2 else []
theorem who_keeps (q : Bool × HousingParty) (v : List Documentation) :
 some (papers q)=some v ↔ (¬q.1 → v=[]) ∧
   (q.1 → match q.2 with
     | .group=>v=[.supplyEvidence,.forwardCopy,.keepCopy]
     | .seller=>v=[.obtainCopy,.keepCopy]
     | .department=>v=[.certify,.issueCopy,.annuallyListNamesAndIdentifiersToFTB]) := by
 rcases q with ⟨a,r⟩;cases a <;>cases r <;>simp [papers,Disposition.certificates,eq_comm]
def groupBuyer (n : Nat) : Project :=
 {(Disposition.sampleHousing true).project with
   route:=.residents,numberSoldOrBuying:=n,
   totalUnitsOrEligibleResidents:=10,lawfulExistingLowerOrVeryLowIncome:=true,qualifies17058:=true}
end TaxLaw.ExchangeGainLaw
