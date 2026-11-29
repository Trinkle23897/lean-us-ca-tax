import TaxLaw.SellerTakingBackProperty
namespace TaxLaw.ExchangeGainLaw
open Lean
open California (Date)
open Disposition (Spousal)
inductive Family where
 | current | former (ended : Date) (underInstrument : Bool) (rebuttalProven : Option Bool)
 | unrelated
 deriving Repr,ToJson,FromJson
def relation (transfer : Date) : Family → Option Bool
 | .current=>some true
 | .unrelated=>some false
 | .former d writing division=>
   if !d.valid || !transfer.valid || transfer.stamp<d.stamp ||
      !(ISO.afterMonths d 12).valid || !(ISO.afterMonths d 72).valid then none
   else if ISO.within d 12 transfer || (writing && ISO.within d 72 transfer)
        then some true else division
/-- Annulment and invalidity can count as dissolution. If the
    favorable presumption fails, the proposed rebuttal must be
    resolved. Examine the whole division, including impediments. -/
def automatic (t d : Date) (written : Bool) :=
 t.stamp≤(ISO.afterMonths d 12).stamp ∨ (written ∧ t.stamp≤(ISO.afterMonths d 72).stamp)
theorem during_or_related (q : Date × Family) (v : Bool) :
 relation q.1 q.2=some v ↔
 match q.2 with
 | .current=>v=true | .unrelated=>v=false
 | .former d w r=>d.valid ∧ q.1.valid ∧ q.1.stamp≥d.stamp ∧ (ISO.afterMonths d 12).valid ∧
       (ISO.afterMonths d 72).valid ∧
       (automatic q.1 d w → v=true) ∧ (¬automatic q.1 d w → r=some v) := by
 rcases q with ⟨t,c⟩
 cases c <;>simp [relation,automatic,ISO.within] <;>grind

inductive Recipient where
 | direct | trust
 | third (requiredByAgreement writtenRequest : Bool) (consentExplicit1041 : Bool)
         (receivedAndFirstReturn : Option (Date × Date))
 | specialRedemption
 deriving Repr,ToJson,FromJson
def authorized : Recipient → Option Bool
 | .direct | .trust=>some true
 | .specialRedemption=>none
 | .third agree ask intent pair=>
    if agree || ask then some true else if !intent then some false else
    pair.bind fun (a,b)=>if a.valid && b.valid then some (decide (a.stamp<b.stamp)) else none
def third : Recipient → Bool
 | .third ..=>true | _=>false
def trust : Recipient → Bool
 | .trust=>true | _=>false
def explicitConsent (pair : Option (Date × Date)) (v : Bool) :=
 ∃ a b,pair=some (a,b) ∧ a.valid ∧ b.valid ∧ (v=true ↔ a.stamp<b.stamp)
theorem on_behalf_of (q : Recipient) (v : Bool) :
 authorized q=some v ↔
 match q with
 | .direct | .trust=>v
 | .specialRedemption=>False
 | .third required request consent dates=>
     (if required ∨ request then v=true else if consent then explicitConsent dates v else v=false) := by
 cases q with
 | direct | trust | specialRedemption=>cases v <;>simp [authorized]
 | third a b c t=>
   cases t with
   | none=>simp [authorized,explicitConsent];grind
   | some pair=>rcases pair with ⟨u,w⟩;simp [authorized,explicitConsent];grind
def relationQuestion (q : Date × Family) := relation q.1 q.2
def separated (k : Nat) (document : Bool) : Date × Family :=
 (⟨2025,4,k⟩,.former ⟨2019,4,15⟩ document (some false))
end TaxLaw.ExchangeGainLaw
