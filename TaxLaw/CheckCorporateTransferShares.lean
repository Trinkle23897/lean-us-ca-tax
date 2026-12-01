import TaxLaw.CheckCorporateRetailFindings
import TaxLaw.IsolatedTransfers

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

/-- One row per ultimate owner. Common units before and after, over
    all simultaneous transfers. A security interest alone contributes zero. -/
structure Participation where
  before : Nat
  after : Nat
  deriving Repr, ToJson, FromJson

def totalHeld (o : List Participation) := (o.map Participation.before).sum
def totalNew (o : List Participation) := (o.map Participation.after).sum
def retained (o : List Participation) := (o.map fun h => min h.before h.after).sum
def alienated (o : List Participation) := (o.map fun h => h.before - h.after).sum

theorem interests_partitioned (owners : List Participation) :
    retained owners + alienated owners = totalHeld owners := by
  induction owners with
  | nil => rfl
  | cons p rest ih =>
      simp only [retained,alienated,totalHeld,List.map_cons,List.sum_cons] at *
      omega

structure BusinessAssets where
  allHeldOrUsed : Nat
  transferred : Nat
  deriving Repr, ToJson, FromJson

structure BusinessTransfer where
  permitActivities : BusinessAssets
  otherBusiness : BusinessAssets
  interests : List Participation
  deriving Repr, ToJson, FromJson

inductive AssetPool where
  | permit | other | worldwide
  deriving Repr, ToJson, FromJson, DecidableEq

/-- Combine worldwide property held or used in all relevant activities.
    For §6281 this includes nonselling activities. -/
def pool (q : BusinessTransfer) : AssetPool → BusinessAssets
  | .permit => q.permitActivities
  | .other => q.otherBusiness
  | .worldwide => ⟨q.permitActivities.allHeldOrUsed + q.otherBusiness.allHeldOrUsed,
                    q.permitActivities.transferred + q.otherBusiness.transferred⟩

def normalizedShares (q : BusinessTransfer) :=
  q.permitActivities.transferred ≤ q.permitActivities.allHeldOrUsed &&
  q.otherBusiness.transferred ≤ q.otherBusiness.allHeldOrUsed &&
  0 < totalHeld q.interests && totalHeld q.interests == totalNew q.interests

def isReorganization (p : AssetPool) (q : BusinessTransfer) : Transport.Transfer :=
  let a := pool q p
  ⟨a.allHeldOrUsed > 0 && a.transferred * 5 ≥ a.allHeldOrUsed * 4,
   retained q.interests * 5 ≥ totalHeld q.interests * 4⟩

def Substantial (p : AssetPool) (q : BusinessTransfer) :=
  let a := pool q p
  a.allHeldOrUsed ≠ 0 ∧
  100 * a.transferred ≥ 80 * a.allHeldOrUsed ∧
  100 * alienated q.interests ≤ 20 * totalHeld q.interests

theorem unchanged_eighty_percent (p : AssetPool) (q : BusinessTransfer) :
    Transport.intact (isReorganization p q) ↔ Substantial p q := by
  have eq := interests_partitioned q.interests
  simp [Transport.intact,isReorganization,Substantial]
  omega

def matchedStock : BusinessTransfer := ⟨⟨100,80⟩,⟨100,0⟩,[⟨6,5⟩,⟨6,5⟩,⟨3,5⟩]⟩

theorem retained_thirteen_fifteenths :
    retained matchedStock.interests = 13 ∧ totalHeld matchedStock.interests = 15 ∧
    Transport.intact (isReorganization .permit matchedStock) ∧
    ¬Transport.intact (isReorganization .worldwide matchedStock) ∧
    ¬Transport.intact (isReorganization .permit {matchedStock with permitActivities := ⟨100,79⟩}) := by
  decide +kernel

end TaxLaw.CheckCorporate
