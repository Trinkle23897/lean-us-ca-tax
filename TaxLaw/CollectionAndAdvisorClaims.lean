import TaxLaw.CollectionDamages
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open TraderRights Procedure
namespace AdvisorClaims
deriving instance Repr, ToJson, FromJson for TraderRights.Exchange
end AdvisorClaims

inductive TaxSuit where
  | advice (x : Communication)
  | entice (x : TraderRights.Exchange)
  | damages (x : Harm)
  deriving Repr, ToJson, FromJson

inductive SuitEffect where
  | noReliefHere
  | assertAttorneyEquivalentPrivilege
  | exclusiveRemedy (forum : String) (byDate : Date) (stayPendingResolution : Bool)
      (awardOnLiabilityCents : Option Nat)
  | claim (x : TraderRights.Judgment)
  deriving Repr, DecidableEq, ToJson

def coversDamages (k : String) (h : Harm) :=
  if !TraderRights.us h then k=="7099" || k=="21021"
  else if h.basis == .lien6325KnowingOrNegligent then k=="US:7432"
  else k=="US:7433"

def judicialEffect (k : String) : ProcedureRule TaxSuit SuitEffect
 | .advice q => do
   guard (["7099.1","21028","US:7525"].contains k && q.communicationDate.valid)
   let irs := k=="US:7525"
   -- Use only the post-2004 federal text. The relevant date is
   -- separately tested by state, including AB 129's effective date.
   guard (!irs || q.communicationDate.year≥2005)
   let protectedHere := if irs then federal q else state (k=="21028") q
   return .onlyWhen protectedHere .noReliefHere .assertAttorneyEquivalentPrivilege
 | .entice q => do
   guard ((k=="US:7435" || k=="21022") && q.discoverableWithReasonableCare.valid &&
     q.brought.valid && q.discoverableWithReasonableCare.stamp≤q.brought.stamp)
   let irs := k=="US:7435"
   let venue := if irs then "US district court" else "CA superior court"
   let pending := q.certifiedChargesOrProsecution || (irs && q.certifiedInvestigation)
   let award := min 50000000 (q.directProximateDamagesWithoutPenaltiesOrSanctionLosses+q.actionCosts)
   return .onlyWhen (enticed irs q) .noReliefHere
     (.exclusiveRemedy venue (months q.discoverableWithReasonableCare 24) pending
       (if q.liabilityFound then some award else none))
 | .damages x => do
   guard (["US:7432","US:7433","7099","21021"].contains k)
   let v ← (damagesCheck x).toOption
   return .onlyWhen (coversDamages k x) .noReliefHere (.claim v)

def civilCase (basis : CivilGround) (exhausted : Bool) :=
  TaxSuit.damages {damagesCase basis with courtFindsExhaustion:=exhausted}

def docketAward (code : String) (basis : CivilGround) (done : Bool) :=
  match resolve (judicialEffect code) (civilCase basis done) with
  | some (.claim x) => some x.awardCents
  | _ => none

theorem cap_depends_on_cause :
  docketAward "US:7432" .lien6325KnowingOrNegligent true=some 124500000 ∧
  docketAward "US:7433" .lien6325KnowingOrNegligent true=none ∧
  docketAward "US:7433" .irsCollectionNegligent true=some 10000000 ∧
  docketAward "US:7433" .irsCollectionRecklessOrIntentional true=some 100000000 ∧
  docketAward "US:7433" .irsCollectionRecklessOrIntentional false=some 0 ∧
  docketAward "7099" .californiaRecklessPublishedProcedures true=some 124500000 := by decide +kernel

def practitioner (whereHeard : Forum) (noncriminal : Bool) :=
  TaxSuit.advice ⟨whereHeard,noncriminal,true,true,true,true,false,false,false,⟨2025,10,1⟩⟩
def certifiedExchange (prosecution : Bool) :=
  TaxSuit.entice ⟨true,true,false,false,false,⟨2023,9,12⟩,⟨2025,9,12⟩,true,prosecution,false,0,0⟩

theorem investigation_and_charges :
  resolve (judicialEffect "US:7435") (certifiedExchange false)=
    some (.exclusiveRemedy "US district court" ⟨2025,9,12⟩ true none) ∧
  resolve (judicialEffect "21022") (certifiedExchange false)=
    some (.exclusiveRemedy "CA superior court" ⟨2025,9,12⟩ false none) ∧
  resolve (judicialEffect "21022") (certifiedExchange true)=
    some (.exclusiveRemedy "CA superior court" ⟨2025,9,12⟩ true none) := by decide +kernel

theorem privilege_follows_venue :
  resolve (judicialEffect "US:7525") (practitioner .federalByOrAgainstUS true)=
    some .assertAttorneyEquivalentPrivilege ∧
  resolve (judicialEffect "7099.1") (practitioner .ftb true)=some .noReliefHere ∧
  resolve (judicialEffect "21028") (practitioner .ftb true)=some .assertAttorneyEquivalentPrivilege ∧
  resolve (judicialEffect "21028") (practitioner .ftb false)=some .noReliefHere := by decide +kernel

theorem forum_and_damages (k : String) (x : TaxSuit) (v : SuitEffect) :
    resolve (judicialEffect k) x=some v ↔ permits (judicialEffect k) x v :=
  prescribed_effect (judicialEffect k) x v
end TaxLaw.ReturnsAndCollectionLaw
