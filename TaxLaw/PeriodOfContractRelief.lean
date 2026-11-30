import TaxLaw.JudgmentOnVoidableContract
namespace TaxLaw.CompanyGroupLaw
open Lean
open California (Date)
open CompanyLife (Relief begin price chargeDays reliefOK cures)

structure ApplicationPeriod where
    review : Relief
    certificate1990 : Bool
    limitations1990Satisfied : Bool
    eventDay : Date
    finalRescission : Bool
    realtyBarAtEvent : Bool
    boardDemandsPenalty : Bool
    deriving Repr,ToJson,FromJson

structure ReliefOrder where
    certifyPeriodPublicPrimaFacieRecordable : Option (Date × Date)
    penalty : Nat
    penaltyDueOnDemandSubjectToSecurity : Bool
    enforceAsNeverVoidableAgainstAll : Bool
    restoreBarredPropertyTransaction : Bool
    deriving Repr,DecidableEq,ToJson

def coherentPeriod (p : ApplicationPeriod) :=
   let x := p.review
   (begin x).valid && x.grantedOn.valid && p.eventDay.valid &&
    (!x.priorRevivorForPeriod || x.exemptUBIT.isSome ||
         x.minimum17941or23153≤x.hypothetical17941And42or23151)

def approvedPeriod (p : ApplicationPeriod) :=
   (!p.certificate1990 || p.limitations1990Satisfied) && reliefOK p.review

def voidabilityRelief (p : ApplicationPeriod) : Option ReliefOrder :=
   if !coherentPeriod p then none else
   if !approvedPeriod p then some ⟨none,0,false,false,false⟩
   else
   let r := p.review
   let restored := cures r p.eventDay p.finalRescission
   some ⟨some (begin r,r.grantedOn),price r,p.boardDemandsPenalty,restored,restored && p.realtyBarAtEvent⟩

def limitsOnCharge (x : Relief) : Nat × Nat :=
    if x.priorRevivorForPeriod then
      x.exemptUBIT.elim (x.minimum17941or23153,x.hypothetical17941And42or23151) (fun n => (0,n))
    else (0,x.periodTax)

theorem bounded_daily_price (x : Relief) (v : Nat) :
    some (price x)=some v ↔ v=max (limitsOnCharge x).1 (min (limitsOnCharge x).2
       (100*(Home.ordinal x.grantedOn+1-Home.ordinal (begin x)))) := by
  cases r : x.priorRevivorForPeriod <;> cases k : x.exemptUBIT <;>
    simp [price,limitsOnCharge,r,k,chargeDays,eq_comm,Nat.mul_comm]

def reliefConditions (p : ApplicationPeriod) : Prop :=
  let r := p.review
  (p.certificate1990 → p.limitations1990Satisfied) ∧ r.correctApplicationAndPeriod ∧
  (begin r).stamp≤r.grantedOn.stamp ∧ (r.metReturnsPaymentsAndPenalty ∨ r.secured23305_2 ∨
     r.approvedDisclosurePerformedAndNotVoid)

def protectedEvent (p : ApplicationPeriod) : Prop :=
   ¬p.finalRescission ∧ (begin p.review).stamp≤p.eventDay.stamp ∧
       p.eventDay.stamp≤p.review.grantedOn.stamp

theorem relief_subject_to_final_order (x : ApplicationPeriod) (v : ReliefOrder) :
    voidabilityRelief x=some v ↔ coherentPeriod x ∧
      ((¬reliefConditions x ∧ v=⟨none,0,false,false,false⟩) ∨
       (reliefConditions x ∧
        v.certifyPeriodPublicPrimaFacieRecordable=some (begin x.review,x.review.grantedOn) ∧
        v.penalty=price x.review ∧ v.penaltyDueOnDemandSubjectToSecurity=x.boardDemandsPenalty ∧
        (v.enforceAsNeverVoidableAgainstAll ↔ protectedEvent x) ∧
        (v.restoreBarredPropertyTransaction ↔ protectedEvent x ∧ x.realtyBarAtEvent))) := by
  have allowed : approvedPeriod x ↔ reliefConditions x := by
    simp [approvedPeriod,reliefOK,reliefConditions];grind
  cases t : approvedPeriod x
  · simp [voidabilityRelief,t,←allowed];grind
  · have yes : reliefOK x.review := by simp [approvedPeriod] at t;grind
    rcases v with ⟨a,b,c,d,e⟩
    simp [voidabilityRelief,t,←allowed]
    rw [Bool.eq_iff_iff (b:=d),Bool.eq_iff_iff (b:=e)]
    simp [cures,yes,protectedEvent,and_assoc];grind

def threeDays (finalOrder : Bool) (ubit : Option Nat) : ApplicationPeriod :=
    ⟨⟨true,⟨2025,1,1⟩,true,⟨2025,9,25⟩,1200,1200,800,ubit,false,false,true,⟨2025,9,27⟩⟩,
       false,false,⟨2025,9,26⟩,finalOrder,true,true⟩
end TaxLaw.CompanyGroupLaw
