import TaxLaw.ServiceTransfer
namespace TaxLaw.ReceiptsLaw
open Lean
open Remuneration
-- Nonlapsing restriction limiting sales to a formula price. Burden
-- of establishing a different value is on the Secretary. Burden for
-- avoiding cancellation compensation is on the taxpayer.
structure Restricted where
  formulaPrice : Nat
  otherValueEstablishedBySecretary : Option Nat
  unrestrictedFMV : Nat
  cancellationCost : Nat
  noncompensatoryEstablished : Bool
  matchingTreatmentEstablishedOrNoDeductor : Bool
  deriving Repr,ToJson,FromJson
def restrictedPrice (x : Restricted) :=
 let price := x.otherValueEstablishedBySecretary.getD x.formulaPrice
 (price, cancelRestriction x.noncompensatoryEstablished x.matchingTreatmentEstablishedOrNoDeductor
     x.unrestrictedFMV price x.cancellationCost)
theorem two_burdens (x : Restricted) (v : Nat × Nat) :
 some (restrictedPrice x) = some v ↔
 v.1=x.otherValueEstablishedBySecretary.getD x.formulaPrice ∧
 (if x.noncompensatoryEstablished ∧ x.matchingTreatmentEstablishedOrNoDeductor then v.2=0
  else v.2=x.unrestrictedFMV-v.1-x.cancellationCost) := by
 cases v;simp [restrictedPrice,cancelRestriction];grind
def cancel (second : Bool) : Restricted := ⟨4900,none,12000,1500,true,second⟩
-- Only the §1036 part of §1031 counts. The same flag tells us to
-- disregard the exchange and carry (a) over to property received.
structure Continuation where
  applies83a : Bool
  similarConditionsAndRestrictions : Bool
  conversionPrivilege : Bool
  exchangeProvision : Nat
  partRelatingTo1036 : Bool
  deriving Repr,ToJson,FromJson
def substituted (x : Continuation) :=
 x.applies83a && x.similarConditionsAndRestrictions &&
 (x.conversionPrivilege || [354,355,356,1036].contains x.exchangeProvision ||
    (x.exchangeProvision==1031 && x.partRelatingTo1036))
theorem replaced_property (x : Continuation) (v : Bool) :
 some (substituted x) = some v ↔
 (v = true ↔ x.applies83a ∧ x.similarConditionsAndRestrictions ∧
  (x.conversionPrivilege ∨ x.exchangeProvision ∈ [354,355,356,1036] ∨
    x.exchangeProvision=1031 ∧ x.partRelatingTo1036)) := by
 simp [substituted];grind
structure MatchEmployer where
  recipientBegin : California.Date
  recipientEnd : California.Date
  providerEnd : California.Date
  includibleABorD2 : Nat
  deriving Repr,ToJson,FromJson
def payYear (x : MatchEmployer) : Option Nat :=
 if !x.recipientBegin.valid || !x.recipientEnd.valid || !x.providerEnd.valid ||
    x.recipientBegin.stamp>x.recipientEnd.stamp then none
 else some (if x.providerEnd.stamp < x.recipientBegin.stamp || x.providerEnd.stamp > x.recipientEnd.stamp
    then 0 else x.includibleABorD2)
theorem employer_match (x : MatchEmployer) (v : Nat) :
 payYear x = some v ↔
   x.recipientBegin.valid ∧ x.recipientEnd.valid ∧ x.providerEnd.valid ∧
   x.recipientBegin.stamp≤x.recipientEnd.stamp ∧
   (if x.recipientBegin.stamp≤x.providerEnd.stamp ∧ x.providerEnd.stamp≤x.recipientEnd.stamp
    then v=x.includibleABorD2 else v=0) := by
 simp [payYear];grind
def yearOfServices (endYear : Nat) : MatchEmployer :=
 ⟨⟨endYear-1,7,1⟩,⟨endYear,6,30⟩,⟨2025,12,31⟩,7500⟩
-- Forfeiture after a valid, unrevoked (b) election on capital stock.
theorem no_recovery_of_wages (x : Nat × Nat) (v : Nat × Nat) :
 some (afterForfeiture x.1 x.2) = some v ↔ v.1=0 ∧
  (if x.1>x.2 then v.2+x.2=x.1 else v.2=0) := by
 cases v;simp [afterForfeiture];grind
end TaxLaw.ReceiptsLaw
