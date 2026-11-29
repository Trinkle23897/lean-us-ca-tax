import TaxLaw.MoverCalculation
namespace TaxLaw.RealLaw
open Lean
def Observed (x : Mover) (v : ClosingReport) :=
    transferred x.move = some v.transferredBase ∧
    prorate x.sharedYear = some v.cashAllocation ∧
    exclusion false (listedSale x) = some v.saleUS ∧ exclusion true (listedSale x) = some v.saleCA ∧
    stateColumn (beforeClosing x) = v.statePropertyBeforeLimit ∧ v.statePropertyBeforeLimit = v.cashAllocation.dollarsRounded ∧
    deduct5e (column x v.agi) = v.capAnd5e ∧ v.tax.total = v.tax.us + v.tax.ca ∧
    ∃ d i y, Home.includeSale (filer x) x.sale = .ok (d,i) ∧ i.localTaxes? = some (beforeClosing x) ∧
      Personal.calculate i = .ok y ∧ v = reportMove x v.transferredBase v.cashAllocation d y
theorem deduction_and_move (x : Mover) (v : ClosingReport) (ok : sellAndMove x = .ok v) : Observed x v := by
  obtain ⟨_,t,p,ht,hp,h⟩ := closing_trace _ _ ok
  unfold taxMove at h
  cases k : Home.includeSale (filer x) x.sale with
  | error e => simp [k,Bind.bind,Except.bind] at h
  | ok u =>
    obtain ⟨d,i⟩ := u
    simp only [k,Bind.bind,Except.bind] at h
    cases y : Personal.calculate i <;> simp [y] at h
    obtain ⟨val,us,ca,separate⟩ := sale_numbers _ _ _ k
    change Home.validate x.sale .single = .ok () at val
    change d.federal = _ at us
    change d.california = _ at ca
    cases h
    refine ⟨ht,hp,?_,?_,rfl,?_,rfl,income_balance _ _ y,_,_,_,k,separate,y,rfl⟩
    · simp [exclusion,listedSale,val,Except.toOption,reportMove,us]
    · simp [exclusion,listedSale,val,Except.toOption,reportMove,ca]
    · simpa [reportMove,stateColumn,SALT.split,beforeClosing] using (closing_counts_once _ _ hp).2.2.1
-- A change exclusively in replacement eligibility cannot shelter gain
-- realized on the old residence or change the paid-tax allocation.
theorem later_basis_only (x : Mover) (m : Realty.Move) (v w : ClosingReport)
    (old : sellAndMove x = .ok v) (changed : sellAndMove {x with move:=m} = .ok w) :
    v.tax = w.tax ∧ v.saleUS = w.saleUS ∧ v.saleCA = w.saleCA ∧ v.cashAllocation = w.cashAllocation := by
  obtain ⟨_,a,_,_,_,_,_,_,d,i,y,k,_,h,q⟩ := deduction_and_move _ _ old
  obtain ⟨_,b,_,_,_,_,_,_,n,j,z,u,_,l,r⟩ := deduction_and_move _ _ changed
  change Home.includeSale (filer x) x.sale = _ at u
  change prorate x.sharedYear = _ at b
  have e : (d,i) = (n,j) := Except.ok.inj (k.symm.trans u)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  have eq : y = z := Except.ok.inj (h.symm.trans l)
  subst z
  exact ⟨by rw [q,r];rfl,by rw [q,r];rfl,by rw [q,r];rfl,Option.some.inj (a.symm.trans b)⟩

-- November 4 closing in a July–June period. The two adults in the
-- comparison both turn 55 in 2025. One birthday is after the sale.
def autumnSale (birthdayBeforeClosing : Bool) : Mover :=
  let sold : California.Date := ⟨2025,11,4⟩
  let m := {boeMove (if birthdayBeforeClosing then 55 else 54) with
     sold,acquired:=⟨2025,12,1⟩,filed:=⟨2025,12,5⟩,originalOwnedOccupiedExemptOn:=sold}
  let a : California.Date := ⟨2005,11,1⟩
  let s : Home.Sale := ⟨sold,a,false,false,false,60,⟨60,60,false,0,24,0,.none⟩,none,none,
     ⟨civilDay sold-civilDay a,0,0,0,0⟩,550000,0,⟨200000,0⟩,⟨200000,0⟩⟩
  ⟨55,100000,10500,7000,m,s,⟨⟨2025,7,1⟩,⟨2026,6,30⟩,sold,3650,true,true,some ⟨2025,11,3⟩⟩,true⟩
end TaxLaw.RealLaw
