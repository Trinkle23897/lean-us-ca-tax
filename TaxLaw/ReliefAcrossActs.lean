import TaxLaw.WhenToClaim
namespace TaxLaw.DamageLaw
open Lean
open Casualty
def CurrentOrEarlier (claim : Allowed) :=
 claim.totals.precedingRawLoss>0 → claim.additionalIfItemizing=0 ∧ claim.usableEitherElection=0 ∧
  claim.lossesAgainstGains=0
theorem never_both (ca : Bool) (t : Loss) (o : Personal.Output) :
 CurrentOrEarlier (thisUnit ca (yearOfHome t o)) := by
 unfold CurrentOrEarlier thisUnit yearOfHome
 simp only [List.foldl_cons,List.foldl_nil]
 have j:=(one_event ca t (lossBucket ca t)).mp rfl
 change (allowance (lossBucket ca t) 0 _).totals.precedingRawLoss>0 → _
 simp only [lossBucket] at j
 simp only [allowance,lossBucket];grind
def HouseClaims (x : DisasterHouse) (v : RecoveryReturn) :=
 let z:=yearOfHome (fireEvent x v.earlierFederal v.earlierState) v.owner
 HouseAndTax x v ∧ paidOnce x ∧
 Gives .rebuild (.assessment x.county.filing) (.assessment v.county.reassessment) ∧
 Gives .regular (.due (Parcel.parcelFor x.county,Parcel.requestFor x.county)) (.due v.county.payment) ∧
 Gives .losses (.earlier (previousUS x)) (.earlier v.earlierFederal) ∧
 Gives .governorPI (.election (previousState x)) (.election v.earlierState) ∧
 Gives .losses (.personal z) (.personal v.casualty.federal) ∧
 Gives .exceptCA (.personal z) (.personal v.casualty.california) ∧
 CurrentOrEarlier v.casualty.federal ∧ CurrentOrEarlier v.casualty.california
theorem afterOneEvent (x : DisasterHouse) (v : RecoveryReturn) (ok : damagedResidence x=.ok v) :
 HouseClaims x v := by
 have each:=assigned_each_year _ _ ok
 obtain ⟨a,b,c,d,e,_,_,g,_⟩:=assigned_each_year _ _ ok
 refine ⟨each,actual_receipts _ _ a,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · rw [entered];exact liftRule _ b
 · rw [entered,c];rfl
 · rw [entered];exact liftRule _ d
 · rw [entered,e];rfl
 · rw [entered,g];rfl
 · rw [entered,g];rfl
 · rw [g];exact never_both false _ _
 · rw [g];exact never_both true _ _
end TaxLaw.DamageLaw
