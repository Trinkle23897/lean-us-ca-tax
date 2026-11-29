import TaxLaw.HoldingThenSelling
namespace TaxLaw.PropertyPartnerLaw
open Lean
def allIncome (b : SellerBook) := b.sale.ordinary+b.allCapital
def filing (x : Selling) (u c : SellerBook) : Personal.Input :=
 let owner := Payout.ordinaryOwner x.wages true u.longCapital (allIncome c-allIncome u)
 let h := {owner.base.household with otherIncome:=u.sale.ordinary,shortTermGains:=u.allCapital-u.longCapital}
 {owner with base:={owner.base with household:=h}}

def simple (x : Selling) (v : SellerBook) :=
  v.sale.ordinary≥0 && v.allCapital≥0 && (x.wages:Int)+allIncome v≤200000

structure TwoSales where
 us : SellerBook
 ca : SellerBook
 owner : Personal.Output
 deriving Repr,ToJson

def matched (x : Selling) (u c : SellerBook) (r : Personal.Output) :=
 r.federal.line.agi == (x.wages:Int)+allIncome u && r.california.worldAGI == (x.wages:Int)+allIncome c
def sell (x : Selling) : Except String TwoSales := do
 if !datesWork x then throw "Confirm a qualifying 2025 cash distribution and entire interest sale after earlier cash admission"
 let some us := book false x x.us | throw "Review federal classification and outside basis"
 let some ca := book true x x.ca | throw "Review CA basis or conflict between former and current §751(d)(3) in RTC §17856"
 if !(simple x us && simple x ca) then throw "Review negative income, capital loss carry, or NIIT threshold"
 let owner ← Personal.calculate (filing x us ca)
 if !matched x us ca owner then throw "Income omitted or duplicated in a jurisdiction"
 return ⟨us,ca,owner⟩

def Computed (x : Selling) (v : TwoSales) :=
 datesWork x ∧ book false x x.us=some v.us ∧ book true x x.ca=some v.ca ∧
 simple x v.us ∧ simple x v.ca ∧ Personal.calculate (filing x v.us v.ca)=.ok v.owner ∧
 v.owner.federal.line.agi=(x.wages:Int)+allIncome v.us ∧
 v.owner.california.worldAGI=(x.wages:Int)+allIncome v.ca

theorem accounts (x : Selling) (v : TwoSales) : sell x=.ok v ↔ Computed x v := by
 constructor
 · intro k
   unfold sell at k
   dsimp only at k
   cases g:datesWork x <;> simp only [g,Bool.not_true,Bool.not_false, Bool.false_eq_true,↓reduceIte] at k
   · cases k
   cases a:book false x x.us <;>simp only [a] at k
   · cases k
   cases b:book true x x.ca <;> simp only [b] at k
   · cases k
   rename_i u c
   split at k
   · cases k
   cases h:Personal.calculate (filing x u c) <;>simp only [h,Bind.bind,Except.bind] at k
   · cases k
   split at k
   · cases k
   cases k
   simp_all [Computed,matched]
 · rintro ⟨z,h,k,a,b,f,g,j⟩
   simp only [sell,z,h,k,a,b,Bool.not_true,Bool.true_and,Bool.false_eq_true,↓reduceIte,f,Bind.bind,Except.bind]
   simp [matched,g,j];rfl

theorem exact_state_difference (x : Selling) (v : TwoSales) (ok : sell x=.ok v) :
 v.owner.california.worldAGI-v.owner.federal.line.agi=x.us.priorBasisChange-x.ca.priorBasisChange := by
 obtain ⟨_,a,b,_,_,_,h,k⟩:=(accounts ..).mp ok
 have p:=one_gain _ _ _ _ a
 have q:=one_gain _ _ _ _ b
 simp only [allIncome] at h k
 omega

def onSale (one : Nat) : Selling :=
 let l:=LocalBook.mk (-10000) 6000 ⟨true,false,false,false⟩ 4000
 ⟨30000,15000,⟨2024,10,7⟩,⟨2025,6,1⟩,38000,⟨2025,10,7+one⟩,32000,2000,
    l,{l with priorBasisChange:= -4000},80000,true⟩
def equalCosts := {onSale 1 with ca:=(onSale 1).us}
def differenceInTiming (one : Nat) :=
 (sell (onSale one)).toOption.map (fun r=>
  (r.us.paidOut.partnerGain,r.ca.paidOut.interestLeft,r.us.longCapital,r.owner.federal.line.agi,
   r.owner.california.worldAGI,r.owner.federal.line.netTax,r.owner.california.netTax,r.owner.netTax))

set_option synthInstance.maxSize 12000 in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem over_one_year :
 differenceInTiming 0=some (3000,3000,0,128000,122000,19787,7101,26888) ∧
 differenceInTiming 1=some (3000,3000,35000,128000,122000,17165,7101,24266) := by
 decide +kernel

theorem unresolved_state (x : Selling) (h:¬byPartnership x.ca.testedInventory)
 (b:x.ca.testedInventory.partner1221a1OrNoncapitalNon1231) : ∀ v, sell x ≠ .ok v := by
 intro v p
 have result:=((valid_book ..).mp ((accounts ..).mp p).2.2.1).2.1
 rw [(moved_paragraph _).1.mpr ⟨h,b⟩] at result
 cases result
end TaxLaw.PropertyPartnerLaw
