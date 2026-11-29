import TaxLaw.AcquisitionCost
import TaxLaw.HomeEnergy
namespace TaxLaw.FinancingLaw
open Lean
open PersonalCredit
deriving instance Repr,ToJson,FromJson for Certificate,MortgageCredit
deriving instance DecidableEq,Repr,ToJson for MortgageUsed
def possibleRate (x : Certificate) :=
 x.qualifiedProgramNoticeVolumeAndResidenceMet ∧ x.rateBps≥1000 ∧ x.rateBps≤5000 ∧
 x.shareInHomeBps≥1 ∧ x.shareInHomeBps≤10000
theorem issued_rate (x : Certificate) : permitted x ↔ possibleRate x := by
 simp [permitted,possibleRate];grind
def entitlement (x : Certificate) := if permitted x then certifiedInterest x else 0
def unrestricted (x : Certificate) := (x.interestOnRemainingCertifiedAmount*x.rateBps+5000)/10000
def restricted (x : Certificate) := (2000*x.shareInHomeBps+5000)/10000
theorem over_twenty_cap (x : Certificate) (v : Nat) :
 some (entitlement x)=some v ↔
 (¬possibleRate x → v=0) ∧
 (possibleRate x → x.rateBps≤2000 → v=unrestricted x) ∧
 (possibleRate x → x.rateBps>2000 → v=min (restricted x) (unrestricted x)) := by
 have cap (a b : Nat) : (min a b+5000)/10000=min ((b+5000)/10000) ((a+5000)/10000) := by omega
 rw [← issued_rate]
 by_cases h:x.rateBps>2000 <;> cases k:permitted x <;>
    simp [entitlement,certifiedInterest,unrestricted,restricted,Nat.mul_comm x.rateBps,k,h,cap] <;> grind
def currentCredit (x : MortgageCredit) := (x.mcc.map entitlement).getD 0
def oldestFirst (x : MortgageCredit) (v : MortgageUsed) : Prop :=
 let c:=currentCredit x
 let room:=x.limitAfterOtherThan23And25D
 v.creditBeforeTaxLimit=c ∧
 v.uses=min room (c+x.from2022+x.from2023+x.from2024) ∧
 v.expires=x.from2022-(room-c) ∧
 v.remaining2023To25=[x.from2023-(room-(c+x.from2022)),
    x.from2024-(room-(c+x.from2022+x.from2023)),c-room]
theorem spend_before_carry (x : MortgageCredit) (v : MortgageUsed) :
 some (useMCC x)=some v ↔ oldestFirst x v := by
 have a : ((x.mcc.filter permitted).map certifiedInterest).getD 0 = currentCredit x := by
   cases k:x.mcc <;> simp [currentCredit,k,Option.filter,entitlement]; split <;> simp_all
 cases v;simp [useMCC,oldestFirst,a,unspent,Nat.sub_sub,Nat.add_assoc];grind
theorem account_every_year (x : MortgageCredit) :
 let u:=useMCC x
 u.uses+u.expires+u.remaining2023To25.sum=currentCredit x+x.from2022+x.from2023+x.from2024 ∧
 u.uses≤x.limitAfterOtherThan23And25D := by
 have h:=(spend_before_carry x _).mp rfl
 obtain ⟨_,spent,expired,left⟩:=h
 simp [spent,expired,left];omega
-- Both deductions before any later general limit on itemization.
-- Supply an independent interest amount otherwise deductible in CA.
def scheduleAandCA (x : MortgageCredit × Nat × Nat) : Nat × Nat :=
 (x.2.1-(useMCC x.1).creditBeforeTaxLimit,x.2.2)
theorem undo_on_ca (x : MortgageCredit × Nat × Nat) (v : Nat × Nat) :
 some (scheduleAandCA x)=some v ↔
 v.1+min x.2.1 (currentCredit x.1)=x.2.1 ∧ v.2=x.2.2 := by
 have h:=(spend_before_carry x.1 _).mp rfl
 cases v; simp [scheduleAandCA,h.1];omega
def apply25 (x : MortgageCredit × Nat × Nat) := (useMCC x.1,scheduleAandCA x)
theorem two_deductions (x : MortgageCredit × Nat × Nat) (v : MortgageUsed × Nat × Nat) :
 some (apply25 x)=some v ↔
 oldestFirst x.1 v.1 ∧ v.2.1+min x.2.1 v.1.creditBeforeTaxLimit=x.2.1 ∧ v.2.2=x.2.2 := by
 have a:=spend_before_carry x.1 v.1
 have b:=undo_on_ca x v.2
 have d:=(spend_before_carry x.1 _).mp rfl
 simp only [apply25,Option.some.injEq,Prod.ext_iff]
 grind [oldestFirst]
def carried (room : Nat) : MortgageCredit × Nat × Nat :=
 (⟨some ⟨true,2000,10000,20000⟩,room,100,200,300⟩,20000,20000)
end TaxLaw.FinancingLaw
