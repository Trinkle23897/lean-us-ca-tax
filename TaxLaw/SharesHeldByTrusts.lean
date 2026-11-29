import TaxLaw.WhollyOwnedBranch
namespace TaxLaw.SubSLaw
open Lean
inductive TrustPath where
 | grantor (treatedAllAndUSOwner : Bool)
 | afterDeath (ceased : California.Date)
 | underWill (transferred : California.Date)
 | primarilyVoting
 | ira (bankOrHoldingCompany408IncludingRoth : Bool) (qualifyingSharesAtEnactment stillHeld : Nat)
 | chapter11Estate
 deriving Repr,ToJson,FromJson
inductive AttributedTo where
 | reject | grantor | grantorEstate | estateOfTestator | votingBeneficiaries | accountOwner | individualEstate
 deriving Repr,DecidableEq,ToJson
structure TrustHolding where
 path : TrustPath
 foreignTrust : Bool
 today : California.Date
 underlyingQualificationChecked : Bool
 deriving Repr,ToJson,FromJson
def twoYear (q : TrustHolding) (d : California.Date) (v : AttributedTo) :=
 let e:=ISO.afterMonths d 24
 if d.valid && e.valid then some (if d.stamp≤q.today.stamp && q.today.stamp<e.stamp then v else .reject)
 else none
def whom (q : TrustHolding) : Option AttributedTo :=
 if !q.today.valid || !q.underlyingQualificationChecked then none
 else if q.foreignTrust then some .reject else
 match q.path with
 | .grantor t =>some (if t then .grantor else .reject)
 | .afterDeath d=>twoYear q d .grantorEstate
 | .underWill d=>twoYear q d .estateOfTestator
 | .primarilyVoting=>some .votingBeneficiaries
 | .ira bank original now=>some (if bank && 0<now && now≤original then .accountOwner else .reject)
 | .chapter11Estate=>some .individualEstate
def EndsInTwo (q : TrustHolding) (d : California.Date) (r v : AttributedTo) :=
 d.valid ∧ (ISO.afterMonths d 24).valid ∧
 v=(if d.stamp≤q.today.stamp ∧ q.today.stamp<(ISO.afterMonths d 24).stamp then r else .reject)
def Attributions (q : TrustHolding) (v : AttributedTo) :=
 q.today.valid ∧ q.underlyingQualificationChecked ∧
 (if q.foreignTrust then v=.reject else
 match q.path with
 | .grantor t=>v=(if t then .grantor else .reject)
 | .afterDeath d=>EndsInTwo q d .grantorEstate v
 | .underWill d=>EndsInTwo q d .estateOfTestator v
 | .primarilyVoting=>v=.votingBeneficiaries
 | .ira b n k=>v=(if b ∧ k≤n ∧ k>0 then .accountOwner else .reject)
 | .chapter11Estate=>v=.individualEstate)
theorem form_and_duration (q : TrustHolding) (v : AttributedTo) :
 whom q=some v ↔ Attributions q v := by
 cases h:q.path <;>simp [whom,Attributions,twoYear,EndsInTwo,h] <;>grind
def receivedByWill (day : Nat) : TrustHolding :=
 ⟨.underWill ⟨2023,11,23⟩,false,⟨2025,11,day⟩,true⟩
end TaxLaw.SubSLaw
