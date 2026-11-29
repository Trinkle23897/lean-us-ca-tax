import TaxLaw.EducationRollover
namespace TaxLaw.ExclusionLaw
open Lean
open Savings
-- One cash distribution reconciled with all other plans, no
-- endorsement of §529 status based solely on an expense type.
structure TuitionClaim where
  household : Personal.Input
  account : Plan529
  school : SchoolDraw
  payment : Savings.Facts
  netAmountsAfterAllAllocationsAndOtherFactsVerified : Bool
  deriving Repr,ToJson,FromJson
def thisClass (q : TuitionClaim) : Draw := ⟨q.payment,classAllowance q.school⟩
def classClaim (q : TuitionClaim) : Savings.Return :=
 ⟨q.household,.tuition q.payment (thisClass q).expensesNetOfOtherUses,
  q.netAmountsAfterAllAllocationsAndOtherFactsVerified⟩
def classReturn (q : TuitionClaim) : Except String Result :=
 if !recognizedPlan q.account || !q.account.individualExpenseSavingsAccount || q.account.issuer != .stateOrAgency ||
   q.payment.date != q.school.date then .error "Verify the §529 savings program and the common distribution date"
 else withdrawal (classClaim q)

def DrawBasis (x : Draw) (v : Result) : Prop :=
 chargeSchool false x=some v.federal ∧ chargeSchool true x=some v.california ∧
 v.owner.netTax=v.owner.federal.line.netTax+v.owner.california.netTax
theorem tuition_sheet (ca : Bool) (x : Draw) (p : Charge)
 (h : compute ca (.tuition x.payment x.expensesNetOfOtherUses)=.ok p) : chargeSchool ca x=some p := by
 unfold compute at h
 dsimp only at h
 split at h
 · contradiction
 rename_i k
 cases Except.ok.inj h
 simp [chargeSchool] at *
 grind

theorem both_draws (q : TuitionClaim) (v : Result) (w : classReturn q=.ok v) :
  Qualifies529 q.account ∧ q.school.date=q.payment.date ∧ DrawBasis (thisClass q) v := by
 unfold classReturn at w
 split at w
 · contradiction
 rename_i passed
 unfold withdrawal at w
 dsimp only at w
 split at w
 · contradiction
 obtain ⟨a,ha,w⟩:=successfulStep w
 obtain ⟨b,hb,w⟩:=successfulStep w
 obtain ⟨n,hn,w⟩:=successfulStep w
 split at w
 · contradiction
 cases Except.ok.inj w
 obtain ⟨t,_,e⟩:=Personal.selected_return _ _ hn
 have y:= (Remuneration.tax_balance n a.additionalTax (e ▸ Personal.net_balance _ t)).1
 have l:=tuition_sheet false (thisClass q) _ ha
 have m:=tuition_sheet true (thisClass q) _ hb
 refine ⟨?_,?_,l,m,y⟩ <;> simp [offered_plan] at passed <;> grind

def paidTutoring (d : Nat) (related : Bool) : TuitionClaim :=
 ⟨Cases.baseline,stateEducation,tutor d related,(tutoring d related).payment,true⟩
def classFigures (d : Nat) (related : Bool) := (classReturn (paidTutoring d related)).toOption.map
 fun x => (x.federal.qualifying,x.federal.taxableEarnings,x.federal.additionalTax,x.california.taxableEarnings,
            x.california.additionalTax,x.owner.federal.line.netTax,x.owner.california.netTax,x.owner.netTax)
end TaxLaw.ExclusionLaw
