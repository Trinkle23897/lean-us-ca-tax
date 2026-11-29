import TaxLaw.RentalOfAnSCompany
namespace TaxLaw.SubSLaw
open Lean
def shareBasis (ca : Bool) (x : SoleS) : SmallFirm.Basis :=
 ⟨x.openingStock,x.directLoan,x.directLoan,profit ca x,⟨0,0,x.cash,false⟩,
    0,if ca then ownLevy x else 0,x.rentalLoss⟩
def basisUsed (ca : Bool) (x : SoleS) := SmallFirm.position (shareBasis ca x)
def remainingEquity (x : SoleS) := x.openingStock+profit false x-x.cash
def AvailableToOwner (x : SoleS) (v : SmallFirm.Movement) :=
 v.dividend=0 ∧ v.distributionCapitalGain=0 ∧ v.debtRestored=0 ∧ v.repaymentGain=0 ∧
 v.basisAllowed=min x.rentalLoss (remainingEquity x+x.directLoan) ∧
 v.heldOver+v.basisAllowed=x.rentalLoss ∧
 v.closingStock=remainingEquity x-x.rentalLoss ∧
 v.closingLoanBasis=x.directLoan-(x.rentalLoss-remainingEquity x)
theorem cash_before_loss (ca : Bool) (x : SoleS) (h : factsComplete x) :
 AvailableToOwner x (basisUsed ca x) := by
 have room : ownLevy x ≤ x.businessProfitBeforeFranchise ∧
    x.cash ≤ x.openingStock+profit false x:=by
     simp only [factsComplete,Bool.and_eq_true,decide_eq_true_eq] at h;omega
 have z : DRD.ratio x.directLoan x.directLoan 0 = 0 := by
   simp [DRD.ratio];omega
 cases ca <;> simp [AvailableToOwner,remainingEquity,basisUsed,SmallFirm.position,SmallFirm.restored,
   SmallFirm.payout,SmallFirm.epLayer,shareBasis,PassThrough.basis,z,profit] at room ⊢ <;>omega
def ownerFilter (ca : Bool) (x : SoleS) : RentalFilter :=
 ⟨(basisUsed ca x).basisAllowed,x.memberRisk,ca || !realty x,true,x.salary+profit false x⟩
def ownerRental (ca : Bool) (x : SoleS) := rental (ownerFilter ca x)
def flows (ca : Bool) (x : SoleS) := (profit ca x:Int)-(ownerRental ca x).deducted
def ShareDeductions (ca : Bool) (x : SoleS) :=
 let a:=basisUsed ca x
 let b:=ownerRental ca x
 AvailableToOwner x a ∧ Deductions (ownerFilter ca x) b ∧
   a.heldOver+b.riskDeferred+b.passiveDeferred+b.deducted=x.rentalLoss
theorem three_suspensions (ca : Bool) (x : SoleS) (h : factsComplete x) : ShareDeductions ca x := by
 have b:=cash_before_loss ca x h
 have k:Deductions (ownerFilter ca x) (ownerRental ca x):=(loss_in_order ..).mp rfl
 refine ⟨b,k,?_⟩
 have m := k.2.1
 simp only [ownerFilter] at m
 have s:=b.2.2.2.2.2.1
 omega
theorem company_can_deduct_without_owner (x : SoleS)
 (low : x.businessProfitBeforeFranchise≤100000) (high : 150000≤x.salary+profit false x) :
 (rental (activeCompany x)).deducted=min (min x.rentalLoss x.companyRisk) 25000 ∧
 (ownerRental true x).deducted=0 := by
 have p:=(Passive.standard_allowance x.businessProfitBeforeFranchise).2.1 (by omega)
 have q:=(Passive.standard_allowance ((x.salary+profit false x:Nat):Int)).1 (by omega)
 simp only [ownerRental,rental,cap,activeCompany,ownerFilter,Bool.true_or,Bool.not_true,Bool.false_eq_true,
   ↓reduceIte,p,q,Nat.min_zero,and_self]
end TaxLaw.SubSLaw
