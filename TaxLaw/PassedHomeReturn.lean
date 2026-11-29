import TaxLaw.NewOwnerSale
namespace TaxLaw.RealLaw
open Lean
def Matched (x : Passage) (v : Sold) :=
  familyEvent x.lot.title = some v.assessmentAtReceipt ∧
  basisOf (deathForm x.lot) x.lot = some v.incomeTaxBasis ∧
  moreThanYear (duration x) = some v.longTerm ∧
  realized (saleValue x v.incomeTaxBasis) = some (v.recognizedGain:Int) ∧
  (∀ ca, exclusion ca (newSale x v.incomeTaxBasis) = some (earned v.recognizedGain)) ∧
  (∃ y, Personal.calculate (afterSale x v.recognizedGain v.longTerm) = .ok y ∧ incomeTaxes y = v.taxes) ∧
  v.taxes.total = v.taxes.us + v.taxes.ca
theorem full_passage (x : Passage) (v : Sold) (e : passAndSell x = .ok v) : Matched x v := by
  obtain ⟨_,r,long,hp,ht,hs⟩ := passage_trace _ _ e
  obtain ⟨f,b⟩ := compared _ _ hp
  let s := newSale x r.incomeTax
  let g := x.proceeds-r.incomeTax.gain
  unfold collectOnSale at hs
  dsimp only at hs
  split at hs
  · simp [Bind.bind,Except.bind,throw,throwThe] at hs
  · rename_i valid
    have good : r.incomeTax.loss ≤ r.incomeTax.gain ∧ r.incomeTax.gain ≤ x.proceeds := by simpa using valid
    cases d : Home.validate s.residence s.filing with
    | error err => simp [s] at d;simp [d,Bind.bind,Except.bind] at hs
    | ok u =>
      cases u
      cases q : Personal.calculate (afterSale x g long) <;> simp only [s,g] at d q <;>
        simp [d,q,Bind.bind,Except.bind] at hs
      cases hs
      refine ⟨f,b,ht,?_,?_,⟨_,q,rfl⟩,income_balance _ _ q⟩
      · apply (subtract_basis _ _).mpr
        simp only [saleValue]
        omega
      · intro ca
        simp [exclusion,d,Except.toOption,two_years_still_required]
-- Selling in the year of inheritance does not imply a short-term gain.
theorem same_year_heir (x : Passage) (v : Sold) (sold : passAndSell x = .ok v)
    (death : deathForm x.lot = true) : v.longTerm = true := by
  exact ((long_treatment _ _).mp (full_passage x v sold).2.2.1).2.mpr (.inl death)
def familySale (day : Nat) (filedEarly : Bool) : Passage :=
  let t : California.Date := ⟨2025,2,day⟩
  let sale : California.Date := ⟨2025,11,15⟩
  let filing : California.Date := if filedEarly then ⟨2025,5,1⟩ else ⟨2025,12,1⟩
  let c : Realty.Claim := ⟨true,.parentChild (.born false),.home true t ⟨2025,4,3⟩,
                              filing,none,some sale,none⟩
  let h : Realty.Transfer := ⟨t,true,true,true,.none,200000,1400000,some c⟩
  ⟨⟨h,200000,1400000,.inherit none⟩,sale,1430000,none,100000,true⟩
def byGift : Passage :=
  let before := familySale 16 true
  {before with donorStart? := some ⟨2001,5,1⟩,lot := {before.lot with transfer:=.gift 1381000 0}}
end TaxLaw.RealLaw
