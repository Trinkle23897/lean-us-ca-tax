import TaxLaw.CoalDefault
import TaxLaw.BenefitNotice
namespace TaxLaw.HealthPlans
open SourceReading Procedure Merchants Lean
inductive Benefit where
  | ordinary
  | accidentDisabilityOnly | liability | liabilitySupplement | workersComp | autoMedical
  | creditOnly | onSiteClinic | regulatoryIncidental
  | limitedDentalVision | longTermNursingHomeOrRelated | regulatoryLimited
  | onlySpecifiedIllness | fixedIndemnity
  | medicareSupplement | militarySupplement | similarGroupSupplement
  deriving Repr,DecidableEq,ToJson,FromJson
def category : Benefit → Nat
  | .ordinary => 0
  | .limitedDentalVision | .longTermNursingHomeOrRelated | .regulatoryLimited => 2
  | .onlySpecifiedIllness | .fixedIndemnity => 3
  | .medicareSupplement | .militarySupplement | .similarGroupSupplement => 4
  | .accidentDisabilityOnly | .liability | .liabilitySupplement | .workersComp | .autoMedical
  | .creditOnly | .onSiteClinic | .regulatoryIncidental => 1
structure Scope where
  isGroup5000b1 : Bool
  governmental : Bool
  qualifiedSmallEmployerReimbursement : Bool
  participatingEmployeesFirstDay : Nat
  benefit : Benefit
  separateInstrument : Bool
  nonintegral : Bool
  uncoordinated : Bool
  eventPaymentIndependent : Bool
  deriving Repr,ToJson,FromJson
def excepted (s : Scope) : Bool :=
 match category s.benefit with
 | 1 => true
 | 2 => s.separateInstrument || s.nonintegral
 | 3 => s.separateInstrument && s.uncoordinated && s.eventPaymentIndependent
 | 4 => s.separateInstrument
 | _ => false
def applies (sectionNo : Nat) (s : Scope) := s.isGroup5000b1 &&
 !s.governmental && !s.qualifiedSmallEmployerReimbursement && !excepted s &&
 (s.participatingEmployeesFirstDay≥2 || sectionNo==9826)
theorem no_public (n : Nat) (s : Scope) (h : s.governmental) :
 applies n s=false := by simp [applies,h]
theorem one_member (n : Nat) (s : Scope) (h : s.participatingEmployeesFirstDay<2) (a : applies n s) :
 n=9826 := by simp [applies] at a; omega
def phsApplies (selfInsured : Bool) (publicHealthSection : Nat) :=
 !(selfInsured && [2716,2718].contains publicHealthSection)
def pbmStart : Date := months ⟨2026,2,3⟩ 30
theorem starts_august : pbmStart = ⟨2028,8,3⟩ := by decide
def pbm (s : Scope) (planYear contract : Date) :=
 applies 9826 s && planYear.valid && contract.valid &&
  pbmStart.stamp≤planYear.stamp && pbmStart.stamp≤contract.stamp
theorem no_2025_contract (s : Scope) (p c : Date) (h : p.year=2025) :
 pbm s p c = false := by
 unfold pbm
 by_cases a : p.valid
 · simp [California.Date.valid] at a
   rw [starts_august]
   have z : p.month≤12 := by omega
   have t : p.day≤31 := by split at a <;> grind
   simp [California.Date.stamp,h]; omega
 · simp [a]
def publicHealth : Article "US:9815" :=
  ⟨direct (fun q : Bool × Nat => phsApplies q.1 q.2)
    (fun _ => "Incorporate applicable PHS Act Title XXVII Part A provisions. They control on conflict.")⟩
def pharmacyReports : Article "US:9826" :=
  ⟨direct (fun q : Scope × Date × Date × Bool => pbm q.1 q.2.1 q.2.2.1)
   (fun (_scope,_plan,_entryExtensionRenewal,requestedQuarterly) =>
     ("Require nonblocking disclosure agreements and relevant information.",if requestedQuarterly then 3 else 6,
       "Months between PBM reports. Preserve Secretary access, same conditions and terms. See 4980D(g)."))⟩
def covered : Article "US:9831" :=
  ⟨onFacts (fun q : Nat × Scope => applies q.1 q.2)⟩
def specified : Article "US:9832" :=
  ⟨onFacts category⟩
def regulate : Article "US:9833" :=
  ⟨direct (fun hipaa104ConsistentAndNecessaryOrAppropriate : Bool => hipaa104ConsistentAndNecessaryOrAppropriate)
    (fun _ => "Secretary may promulgate regulations, including interim final rules.")⟩
def excise : Article "US:9834" :=
  ⟨EmployeePlan.groupHealth.rule⟩
def ordinary (n : Nat) : Scope := ⟨true,false,false,n,.ordinary,false,false,false,false⟩
end TaxLaw.HealthPlans
