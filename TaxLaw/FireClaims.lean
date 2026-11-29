import TaxLaw.SettlementExemption
namespace TaxLaw.ExclusionLaw
open Lean
open Disaster
structure Revival where
  claim : Claim
  periodBeforeAndBarredAsOfEffective : Bool
  overpaymentFromApplyingThisSection : Nat
  filed : California.Date
  deriving Repr, FromJson, ToJson

-- Only a new claim following enactment. The baseline period is
-- closed even by res judicata. A cap on what MAY be refunded.
def overcomeBar (co : Bool) (r : Route) (p : Revival) : Option Nat :=
 if !p.filed.valid || p.filed.stamp < 20220929 then none
 else some (if p.periodBeforeAndBarredAsOfEffective && p.filed.stamp<20230929 &&
     (r == .trust || r == .edison) && qualifies co r p.claim && p.claim.taxYear≤2022
     then p.overpaymentFromApplyingThisSection else 0)
def Revives (co : Bool) (r : Route) (p : Revival) : Prop :=
 (r=.trust ∨ r=.edison) ∧ p.periodBeforeAndBarredAsOfEffective ∧ p.claim.taxYear≤2022 ∧
 p.filed.stamp≤20230928 ∧ Requirements co r p.claim
theorem special_window (co : Bool) (r : Route) (p : Revival) (v : Nat) :
 overcomeBar co r p=some v ↔ p.filed.valid ∧ 20220929≤p.filed.stamp ∧
 (Revives co r p → v=p.overpaymentFromApplyingThisSection) ∧
 (¬Revives co r p → v=0) := by
 simp [overcomeBar,Revives,← grounds_for_settlement]; grind
def claimDate (r : Route) (day : Nat) : Revival :=
 ⟨{incidentFacts r with taxYear:=2021},true,800,⟨2023,9,day⟩⟩

structure ProofRequest where
 payment : Claim
 ftbSeeksEntityRecords : Bool
 taxpayerSeeksEntityRecords : Bool
 taxpayerAskedForNecessaryInfo : Bool
 annualListNamesAddressesDatesAmounts : Bool
 furnishedAsFTBRequests : Bool
 furnishedAsTaxpayerRequests : Bool
 taxpayerProvidedAllPrescribedInformation : Bool
 deriving Repr, ToJson, FromJson

-- Compliance with this section. Entity and taxpayer may have
-- concurrent obligations. A failure does not itself deny relief.
def requestsMet (co : Bool) (r : Route) (p : ProofRequest) : Option Bool :=
 if !qualifies co r p.payment || (r == .edison && co && p.payment.incident == .woolsey2018) then none
 else
   let first := if r == .trust then p.annualListNamesAddressesDatesAmounts else p.furnishedAsFTBRequests
   let entity := decide (p.ftbSeeksEntityRecords → first)
   if r == .general then
     some (entity && decide (p.taxpayerSeeksEntityRecords → p.furnishedAsTaxpayerRequests) &&
                     decide (p.taxpayerAskedForNecessaryInfo → p.taxpayerProvidedAllPrescribedInformation))
   else some entity
theorem responses_due (co : Bool) (r : Route) (p : ProofRequest) (v : Bool) :
 requestsMet co r p=some v ↔ Requirements co r p.payment ∧
 ¬(co ∧ r=.edison ∧ p.payment.incident=.woolsey2018) ∧
 (v=true ↔
    (p.ftbSeeksEntityRecords → (if r=.trust then p.annualListNamesAddressesDatesAmounts
                                     else p.furnishedAsFTBRequests)) ∧
    (r=.general → (p.taxpayerSeeksEntityRecords → p.furnishedAsTaxpayerRequests) ∧
                       (p.taxpayerAskedForNecessaryInfo → p.taxpayerProvidedAllPrescribedInformation))) := by
 have fact (u : Bool) : u=v ↔ (v=true ↔ u=true) := by cases u <;> cases v <;> simp
 cases r <;> simp [requestsMet,← grounds_for_settlement,fact] <;> grind
def requested (r : Route) : ProofRequest :=
 ⟨incidentFacts r,true,true,true,true,true,true,false⟩
def thomasRequest : ProofRequest :=
 let p := requested .edison
 {p with payment:={p.payment with incident:=.thomas2017}}
end TaxLaw.ExclusionLaw
