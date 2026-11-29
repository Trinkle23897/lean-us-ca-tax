import TaxLaw.LegacyCourt
namespace TaxLaw.Legacy
open Lean SourceReading
def controller : Article "CA:14101" :=
  ⟨direct (fun withinPart : Bool => withinPart) (fun _ => "State Controller administers")⟩
def office : Article "CA:16900" := ⟨controller.rule⟩
def employing : Article "CA:14102" :=
  ⟨direct (fun necessary : Bool => necessary) (fun _ => "may employ assistants including attorneys")⟩
def gstEmployees : Article "CA:16901" := ⟨employing.rule⟩
def ruleMaking : Article "CA:14103" :=
  ⟨direct (fun administrativeOrEnforcement : Bool => administrativeOrEnforcement)
    (fun _ => "Controller may make and enforce regulations and limit retroactivity")⟩
def gstRegulation : Article "CA:16902" := ⟨ruleMaking.rule⟩
def requestedLaw : Article "CA:14104" :=
  ⟨direct (fun a : Bool => a) (fun _ => ("Controller distributes statute",0))⟩
def specialEmployment : Article "CA:14151" :=
  ⟨direct (fun q : Bool × Bool × Bool × Nat => (q.1 || q.2.1) && q.2.2.1)
     (fun (_,_,_,reasonableExpenses) =>
       ("with Attorney General concurrence may specially employ in or out of state",reasonableExpenses))⟩
def cooperation (agency : String) :=
  direct (fun v : Bool × Bool => v.1 && v.2)
     (fun _ => (agency,"report relevant transfer indication to Controller under agreed rules"))
def incomeAgency : Article "CA:16903" := ⟨cooperation "Franchise Tax Board"⟩
def equalization : Article "CA:16904" := ⟨cooperation "State Board of Equalization"⟩
def selfAppear : Article "CA:16905" :=
  ⟨direct (fun gstCourtMatter : Bool => gstCourtMatter) (fun _ => "Controller may appear on own motion for state")⟩

structure Secret where
  acquiredByOffice : Bool
  neededToEnforce : Bool
  localStateFederalAdministeringTax : Bool
  controllerPermittedUnderRules : Bool
  formerOrCurrentOfficial : Bool
  disclosedFromInspectionOrExamination : Bool
def inspection (v : Secret) :=
  v.localStateFederalAdministeringTax && v.controllerPermittedUnderRules
def confidential (v : Secret) :=
  v.acquiredByOffice && !v.neededToEnforce && !inspection v
def unauthorizedDisclosure (v : Secret) :=
  confidential v && v.formerOrCurrentOfficial && v.disclosedFromInspectionOrExamination
def privacy : Article "CA:14251" :=
  ⟨direct Secret.acquiredByOffice (fun z =>
    (confidential z,if unauthorizedDisclosure z then some "felony, Penal Code 1170(h) upon conviction" else none))⟩
def gstSecret : Article "CA:16910" := ⟨privacy.rule⟩
def allowOfficial : Article "CA:14252" := ⟨direct Secret.acquiredByOffice inspection⟩
def allowSkip : Article "CA:16911" := ⟨allowOfficial.rule⟩
theorem office_alone (z : Secret) (h : z.acquiredByOffice)
   (n : z.neededToEnforce = false) (a : !z.controllerPermittedUnderRules) :
    confidential z := by simp_all [confidential,inspection]

def estateFund : Article "CA:14301" :=
  ⟨direct (fun s : Bool × Nat => s.1) (fun (_,amountReceivedByTreasurer) => ("Estate Tax Fund",amountReceivedByTreasurer))⟩
def cleared : Article "CA:16950" :=
  ⟨direct (fun _ : Bool × Nat => true)
    (fun (clear,amount) => ("Controller for Treasurer","Estate Tax Fund",if clear then amount else 0))⟩
def allocation (fund estateRefunds gstRefunds : Nat) (order : Bool) :=
  let r := min fund (estateRefunds+gstRefunds)
  let t := if order then fund-r else 0
  (r,t,fund-r-t)
def appropriated : Article "CA:14302" :=
  ⟨direct (fun _ : Nat × Nat × Nat × Bool => true) (fun (f,e,g,o) => allocation f e g o)⟩
theorem general_fund_last (f e g : Nat) (order : Bool) :
    let x := allocation f e g order
    x.1 + x.2.1 + x.2.2 = f ∧ (x.2.1 > 0 → x.1 = e+g ∧ order = true) := by
  cases order <;> simp [allocation] <;> omega
end TaxLaw.Legacy
