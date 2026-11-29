import TaxLaw.SpousalTrustBenefits
namespace TaxLaw.FiduciaryLaw
open Lean
open TrustIncome (OwnerSplit)

/-- One entire domestic portion, holding ordinary taxable
    interest. The grantor, a different powerholder and every
    trustee are resident in California. Both individual returns
    are independent. Excludes ING, S shares and support payments. -/
structure TwoPersons where
  powers : TrustIncome.Powers
  grantorWages : Nat
  holderWages : Nat
  solelyOrdinaryResidentNoINGOrOtherItems : Bool
  deriving Repr, ToJson, FromJson

def scopedOwners (x : TwoPersons) :=
  x.solelyOrdinaryResidentNoINGOrOtherItems && x.grantorWages≥60000 && x.holderWages≥60000 &&
  !x.powers.foreignTransferor679 && x.powers.currentSupportOfAnotherActuallyPaid==0

def employeeInput (wages interest : Nat) :=
  ResidencyFlow.blank {California.Examples.worker with wages,taxableInterest:=interest} .resident

structure OwnerBills where
  portions : OwnerSplit
  grantor : Personal.Output
  holder : Personal.Output
  fiduciary : TrustIncome.InterestTax
  allTaxpayers : Int
  deriving Repr, ToJson

def unownedTax (s : OwnerSplit) :=
  TrustIncome.interestTax (.trust false false) s.separateTrust s.separateTrust

def grantorAndHolder (x : TwoPersons) : Except String OwnerBills := do
  if !scopedOwners x then
    throw "Verify one ordinary interest stream, domestic grantor ownership, both resident returns and no ING adjustment."
  let a ← TrustIncome.assignPowers x.powers
  let g ← Personal.calculate (employeeInput x.grantorWages a.grantorOrTransferor)
  let b ← Personal.calculate (employeeInput x.holderWages a.otherIncomePower)
  let k := unownedTax a
  return ⟨a,g,b,k,g.netTax+b.netTax+k.federal+k.stateTax⟩

def PaidOnce (x : TwoPersons) (v : OwnerBills) :=
  scopedOwners x ∧ Incidence x.powers v.portions ∧
  Personal.calculate (employeeInput x.grantorWages v.portions.grantorOrTransferor)=.ok v.grantor ∧
  Personal.calculate (employeeInput x.holderWages v.portions.otherIncomePower)=.ok v.holder ∧
  v.fiduciary=unownedTax v.portions ∧
  v.allTaxpayers=v.grantor.federal.line.netTax+v.grantor.california.netTax+
      v.holder.federal.line.netTax+v.holder.california.netTax+v.fiduciary.federal+v.fiduciary.stateTax

theorem only_remainder_stays_in_trust (x : TwoPersons) (v : OwnerBills) (e : grantorAndHolder x=.ok v) :
    PaidOnce x v := by
  have totals (p : Personal.Input) (q : Personal.Output) (h : Personal.calculate p = .ok q) :
      q.netTax = q.federal.line.netTax+q.california.netTax := by
    obtain ⟨_,_,rfl⟩ := Personal.selected_return _ _ h
    rfl
  unfold grantorAndHolder at e
  split at e
  · cases e
  · rename_i ok
    obtain ⟨split,h,owner⟩ := RetirementLaw.fromStep _ _ e
    obtain ⟨g,ug,rest⟩ := RetirementLaw.fromStep _ _ owner
    obtain ⟨b,ub,endTax⟩ := RetirementLaw.fromStep _ _ rest
    cases endTax
    have sp : Incidence x.powers split :=
      (grantor_takes_precedence ..).mp (by simp [grantorSplit,h,Except.toOption])
    exact ⟨by simpa using ok,sp,ug,ub,rfl,by simp [totals _ _ ug,totals _ _ ub,Int.add_assoc]⟩

def whoPays (value : Nat) (power : Bool) : TwoPersons :=
  ⟨{TrustIncome.interested value with otherCanVestAloneOrRetainsAfterRelease:=power},
     205000,100000,true⟩
end TaxLaw.FiduciaryLaw
