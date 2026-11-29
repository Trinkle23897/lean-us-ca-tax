import TaxLaw.ClosedRefundPeriods
namespace TaxLaw.ProtectedLaw
open Lean
open Redress
deriving instance Repr,ToJson,FromJson for Cause,Regime,Source,FundInterest,Redress.Recovery,Redress.Compensation,Provision

def oldAward (law : Provision) (x : Redress.Compensation) :=
 if eligible law x then some (relief law x) else none
def PastPersecution (law : Provision) (x : Redress.Recovery) : Prop :=
 let his:=x.payee=.victim ∨ x.payee=.heir ∨ x.payee=.estate
 match law with
 | .restitution => x.date.year≥2000 ∧ his ∧
    (x.persecution=.naziOrAxis ∨ x.persecution=.naziControlledOrAllied) ∧
    (x.basisForPersecution=.race ∨ x.basisForPersecution=.religion ∨
     x.basisForPersecution=.physicalOrMentalDisability ∨ x.basisForPersecution=.sexualOrientation) ∧
    (x.source=.dueToStatus ∨ x.source=.wartimeLostAsset)
 | .settlement => x.date.year≥2005 ∧ his ∧ x.persecution=.ottoman1915to1923 ∧
    (x.basisForPersecution=.race ∨ x.basisForPersecution=.religion) ∧
    (x.source=.dueToStatus ∨ x.source=.period1915to1923Compensation)
 | .claims => x.source=.germanUnresolvedClaims ∨
   (x.source=.settledRecovery ∧ (x.payee=.victim ∨ x.payee=.heir ∨ x.payee=.beneficiary) ∧
     x.persecution=.naziOrAxis ∧ x.persecutionYear≥1933 ∧ x.persecutionYear≤1945 ∧
     x.assetOwnedYear≥1920 ∧ x.assetOwnedYear≤1945 ∧ x.withheldSince1945 ∧
      1995≤x.firstRecoveryYear ∧ x.firstRecoveryYear≤x.date.year)
def Redressed (law : Provision) (x : Redress.Compensation) (v : Nat × Option Nat) : Prop :=
 match x with
 | .interest f n d => v=(n,none) ∧ d.valid ∧
   ((law=.restitution ∧ d.year≥2000 ∧
     (f=.litigation964849 ∨ f=.internationalInsuranceAgreement ∨ f=.USRestitution)) ∨
    (law=.settlement ∧ d.year≥2005 ∧ (f=.internationalSettlementOrganization ∨ f=.USSettlement)))
 | .received p => p.date.valid ∧ PastPersecution law p ∧
    v.1=p.propertyValueAtReceipt+p.cashIncludingInterest ∧
    v.2=(if law=.claims ∧ p.source=.settledRecovery then none else some p.propertyValueAtReceipt)
theorem separate_awards (l : Provision) (x : Redress.Compensation) (v : Nat × Option Nat) :
 oldAward l x=some v ↔ Redressed l x v := by
 have cond (c : Cause) : c ≠ .other ↔
    (c=.race ∨ c=.religion ∨ c=.physicalOrMentalDisability ∨ c=.sexualOrientation) := by cases c <;> simp
 cases x <;> cases l <;> simp [oldAward,Redressed,eligible,relief,PastPersecution,receivedOn,restitution,cond] <;> grind
def familyProperty (s : Source) : Redress.Compensation := .received
 ⟨.heir,.naziOrAxis,.religion,1940,s,1920,true,1995,1000,78000,⟨2025,7,6⟩⟩
end TaxLaw.ProtectedLaw
