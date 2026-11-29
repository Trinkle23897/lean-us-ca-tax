import TaxLaw.DefinitionRules
import TaxLaw.ReceiptVersions
namespace TaxLaw.DefinitionLaw
open Lean
def ask (c : Code) (q : Question) : Given := ⟨c,some true,q⟩
def Gives (c : Code) (q : Question) (v : Reply) :=
   consequence (ask c q) = .effect v
theorem entered (c : Code) (q : Question) (v : Reply) :
    Gives c q v ↔ (findRule c q).result = some v := by
  change LiteralLaw.attach (program c) (some true) q = .effect v ↔ _
  rw [LiteralLaw.complete_effect]
  simp [program,library,ByText.Group.program,(findRule c q).correct v]
theorem liftRule {α : Type} (ctor : α → Reply) {v : α} {r : Option α}
   (ok : r = some v) : r.map ctor = some (ctor v) := by rw [ok];rfl

set_option maxRecDepth 25000 in
set_option maxHeartbeats 2800000 in
theorem table_verbatim : Code.life.words[29]?=some corridorRow := by decide +kernel
theorem corridor_from_table (y v : Nat) :
  Gives .life (.bands y) (.bands v) ↔ ∃ b∈corridorTable,interpolates y v b := by
 rw [entered,←ratable_per_full_year]
 change (asPrinted y).map Reply.bands=some (.bands v) ↔ _
 simp
theorem site_and_contract (x : Remittance) (v : PayrollRule) :
 Gives .siteEmployer (.remit x) (.remit v) ↔ Attribution x v := by
 rw [entered,←exclusions_before_percentage]
 change (employerFor x).map Reply.remit=some (.remit v) ↔ _
 simp

def AllocatedOnReturn (x : Benefits) (v : Returns8853) :=
  Submitted8853 x v ∧ Gives .care (.careYear x.claims) (.careYear v.twoPeriods) ∧
           Gives .pitPolicy (.careYear x.claims) (.careYear v.twoPeriods)
theorem insurance_for_each (x : Benefits) (v : Returns8853) (h : resident8853 x=.ok v) :
 AllocatedOnReturn x v := by
 have r:=(allocated_only_to_this_holder _ _).mp h
 have k:=liftRule .careYear ((separate_statements _ _).mpr r.2.1)
 exact ⟨r,(entered ..).mpr k,(entered ..).mpr k⟩

/-- All four distribution sections produce the same rates on the
    established taxable base of the specified jurisdiction. -/
def PenaltyOnShare (t : Taking) (ca : Bool) (n billed : Nat) :=
 ∃ k,ReceiptsLaw.Gives (if ca then .statePensions else .pensions)
                     (.additional (earlyMeasure t n)) (.additional k) ∧
     ReceiptsLaw.Gives (if ca then .earlierCalifornia else .earlierPensions)
                     (.additional (earlyMeasure t n)) (.additional k) ∧
     billed=(k+500)/1000
theorem extra_both_versions (t : Taking) (ca : Bool) (n : Nat) :
 PenaltyOnShare t ca n (surcharge ca t true n) := by
 refine ⟨ReceiptsLaw.addition72 ca (earlyMeasure t n),?_,?_,rfl⟩ <;>
     apply (ReceiptsLaw.entered ..).mpr <;>cases ca <;>rfl

def PairedWithdrawal (x : Partial) (v : TaxedHolder) :=
 let p:=v.policy
 PartialCorrect x p ∧ OnTwoReturns x.resident p.bill v.owner ∧
 Gives .life (.qualify x.contract) (.qualify p.contract) ∧
 Gives .mec (.paidPolicy x) (.paidPolicy p) ∧
 Gives .pitPolicy (.paidPolicy x) (.paidPolicy p) ∧
 (p.contract.modifiedEndowment → PenaltyOnShare x.timing false p.us.taxable p.bill.extraUS ∧
                                PenaltyOnShare x.timing true p.ca.taxable p.bill.extraCA) ∧
 (¬p.contract.modifiedEndowment → p.bill.extraUS=0 ∧ p.bill.extraCA=0)
theorem contract_on_both (x : Partial) (v : TaxedHolder) (h : payerTax x=.ok v) :
 PairedWithdrawal x v := by
 obtain ⟨p,d⟩:=(insured_both_jurisdictions _ _).mp h
 have c:=liftRule .qualify ((required_times _ _).mpr p.2.1)
 have w:=liftRule .paidPolicy ((partial_receipt _ _).mpr p)
 refine ⟨p,d,(entered ..).mpr c,(entered ..).mpr w,(entered ..).mpr w,?_,?_⟩
 · intro k; rw [p.2.2.2.2.2]
   simp only [additions,k]
   exact ⟨extra_both_versions ..,extra_both_versions ..⟩
 · intro k; rw [p.2.2.2.2.2];simp [surcharge,k,additions]
end TaxLaw.DefinitionLaw
