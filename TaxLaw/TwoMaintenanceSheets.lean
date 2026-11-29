import TaxLaw.ThreePayments
namespace TaxLaw.ReceiptsLaw
open Lean
open TaxCode.Individual
-- Each unmarried 63-year-old lives in CA all year. Dispute-free
-- U.S. wage, unemployment, SS and maintenance items only.
-- Benefits are net amounts actually received, not entitlements.
structure Single where
  w2 : Nat
  statutoryUnemployment : Nat
  social : Benefits.Receipts
  lump : Option Benefits.Election
  deriving Repr,ToJson,FromJson
structure Divorce where
  payer : Single
  payee : Single
  record : Alimony.Support
  verifiedNoOtherItemsOrElections : Bool
  deriving Repr,ToJson,FromJson
def userFor (x : Divorce) (pays : Bool) := if pays then x.payer else x.payee
def forSpouse (x : Divorce) (pays : Bool) := {x.record with payer := pays}
def alimony (x : Divorce) (payer ca : Bool) := Alimony.compute (forSpouse x payer) ca
def job (x : Single) : Benefits.Jobless := ⟨true,true,2025,false,x.statutoryUnemployment,0,x.w2⟩
def baseline (x : Divorce) (pays : Bool) : Int :=
   (userFor x pays).w2+(userFor x pays).statutoryUnemployment+(alimony x pays false).change
def socialQuery (x : Divorce) (pays : Bool) : Lump :=
   let p := userFor x pays
   ⟨⟨.single,false,baseline x pays,0,p.social⟩,p.lump,true⟩
def socialTax (x : Divorce) (b : Bool) := roundDollar (smallest (socialQuery x b)) 40
def usAGI (x : Divorce) (b : Bool) := baseline x b + socialTax x b
def caAGI (x : Divorce) (b : Bool) := (userFor x b).w2+(alimony x b true).change
def atMostRegular (x : Divorce) (b : Bool) :=
   checkedElection (socialQuery x b) &&
   (userFor x b).social.repaid ≤ Benefits.received (userFor x b).social &&
   33000 ≤ (userFor x b).w2 && (userFor x b).w2 < 200000 &&
   33000 ≤ usAGI x b && usAGI x b ≤ 150000 && 33000 ≤ caAGI x b && caAGI x b ≤ 150000
def acceptedPair (x : Divorce) :=
   x.verifiedNoOtherItemsOrElections && x.record.payer && eligibleHistory x.record &&
   atMostRegular x true && atMostRegular x false
theorem on_either_side (x : Divorce) (b : Bool) (h : acceptedPair x) :
   atMostRegular x b ∧
   (∀ ca, alimonyEntry b ca (forSpouse x b) = some (alimony x b ca)) ∧
   measure85 false (job (userFor x b)) = some (userFor x b).statutoryUnemployment ∧
   measure85 true (job (userFor x b)) = some 0 ∧
   taxablePart false (socialQuery x b) = some (socialTax x b) ∧
   taxablePart true (socialQuery x b) = some 0 := by
   have k : atMostRegular x b := by cases b <;> grind [acceptedPair]
   have t : eligibleHistory (forSpouse x b) = eligibleHistory x.record := rfl
   have v : taxablePart false (socialQuery x b) = some (socialTax x b) := by
     rw [permitted_inclusion]
     exact ⟨by grind [atMostRegular],by simp [socialTax,roundDollar];omega⟩
   have ac : eligibleHistory (forSpouse x b) = true := by rw [t]; grind [acceptedPair]
   refine ⟨k,?_,?_,?_,v,(full_lump_limit _ _ v).2.2⟩
   · intro ca
     simp [alimonyEntry,alimony,ac,show (forSpouse x b).payer = b from rfl]
   · simp [measure85,job,Benefits.compensation,Benefits.pandemic,Benefits.gross]
   · simp [measure85,job]
theorem both_opposite (x : Divorce) (ca : Bool) :
   (alimony x true ca).included = (alimony x false ca).deducted ∧
   (alimony x true ca).deducted = (alimony x false ca).included ∧
   (alimony x true ca).change+(alimony x false ca).change = 0 := by
  change (Alimony.post true _ _).included = (Alimony.post false _ _).deducted ∧ _
  refine ⟨rfl,rfl,?_⟩
  exact (Alimony.reciprocal (Alimony.total x.record ca false 2025) (Alimony.recapture x.record ca)).1
def onDivorce (signing : Nat) : Divorce :=
  ⟨⟨100000,0,⟨0,0,0,0⟩,none⟩,⟨36000,2400,⟨26000,0,0,0⟩,none⟩,
   decreaseInPayments signing true,true⟩
end TaxLaw.ReceiptsLaw
