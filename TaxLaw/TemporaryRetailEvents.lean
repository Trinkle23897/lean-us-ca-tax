import TaxLaw.CeasingToHoldAPermit
namespace TaxLaw.RetailTransactionsLaw
open Lean
open Permits
open California

structure Organizer where
   licensedOrNontaxableSellerEvidenceBeforeRenting : Bool
   mayAskForDriversLicenseOnApprovedForm : Bool
   deliverVendorListBy : Option Nat
   retainRecordsUnder7053 : Bool
   listAgentsAndPrincipalsBy : Option Nat
   penaltyCeilingDollars : Nat
   deriving Repr,ToJson,DecidableEq

def appliesToOperator (s : Event) := special s && !excluded s

def requestedAtTradeShow (s : Event) :=
   tradeFair s && s.boardFoundNecessaryAndRequestedEvidence

def forShow (s : Event) : Organizer :=
    ⟨false,false,none,false,some (Statute.plusDays 10 s.endDate).stamp,1000*s.willfulFailures⟩

def forMarket (s : Event) : Organizer :=
    let docs := s.boardFoundNecessaryAndRequestedEvidence
    ⟨docs,docs,(nextList s.previousListDemandsThisYear s.writtenListDemand).map Date.stamp,
      true,none,1000*s.failureCount⟩

def neither : Organizer := ⟨false,false,none,false,none,0⟩

def organizer (s : Event) :=
    if appliesToOperator s then forMarket s else if requestedAtTradeShow s then forShow s else neither

theorem different_types_of_events (s : Event) :
    (appliesToOperator s ↔
       (s.regularBusinessSales ∨ (s.personsOfferingSaleOrExchange≥2 ∧ s.chargesToDisplayOrAdmit)) ∧
        (s.barredByAllContracts ∨ s.purelyEducationalOrInformational → s.actualSaleAtEvent) ∧
         ¬tradeFair s) ∧
    (tradeFair s ↔ ¬s.generalPublicAdmitted ∧ s.onlyOrdersFromSellersForResale ∧ s.exempt501cOperator) := by
    simp [appliesToOperator,special,excluded,tradeFair];grind

theorem vendor_or_agent_reporting (s : Event) (r : Organizer) :
   some (organizer s)=some r ↔
     (appliesToOperator s ∧ r=forMarket s) ∨
     (requestedAtTradeShow s ∧ r=forShow s) ∨
     (¬appliesToOperator s ∧ ¬requestedAtTradeShow s ∧ r=neither) := by
   simp [organizer,appliesToOperator,requestedAtTradeShow,excluded];grind

theorem frequent_demands (k : Nat) (d : Date) :
   nextList k (some d)=if k<3 then some (Statute.plusDays 30 d) else none := by simp [nextList]

structure AlternativeList where
   operatorWithin6073 : Bool
   validPermitVerified : Bool
   certificateNoTaxableItemsObtained : Bool
   requiredBusinessCode21663Forms : Bool
   deriving Repr,ToJson,FromJson

def noMoreForms (s : AlternativeList) :=
     s.operatorWithin6073 && (s.validPermitVerified || s.certificateNoTaxableItemsObtained) &&
      s.requiredBusinessCode21663Forms

theorem deemed_operator_compliance (s : AlternativeList) (v : Bool) :
    some (noMoreForms s)=some v ↔
       (v ↔ s.operatorWithin6073 ∧ s.requiredBusinessCode21663Forms ∧
         (s.validPermitVerified ∨ s.certificateNoTaxableItemsObtained)) := by
    simp [noMoreForms];grind

/-- The ordinary §6073(b) list contains permit number and name.
    Nonholders instead supply name, address and license number.
    At a trade show, the requested list identifies representatives
    soliciting orders and their principals, by name and address. -/
def tradeMeet (publicAccess : Bool) : Event :=
    ⟨true,12,true,false,false,false,publicAccess,true,true,true,
     some ⟨2025,4,2⟩,2,⟨2025,4,14⟩,2,1⟩
end TaxLaw.RetailTransactionsLaw
