import TaxLaw.ReturnExcess
namespace TaxLaw.ExciseReimbursement
open SourceReading Procedure Merchants Lean
def suitHere (sacramentoOnly agCity : Bool) (p : Recourse) :=
 rightToSue {p with competentSacramentoCourt :=
    if sacramentoOnly then p.competentSacramentoCourt else agCity} false
def disallow (payerOnly successorExcluded assignee successorBusiness actualPayer : Bool) :=
 (assignee && !(successorExcluded && successorBusiness)) || (payerOnly && !actualPayer)
structure FuelAward where
 plaintiffWon : Bool
 awardCents : Nat
 motorDue : Nat
 useDue : Nat
 dieselDue : Nat
 deriving Repr,ToJson,FromJson
structure SettlementAmount where
 offset : Nat
 back : Nat
 debtRemaining : Nat
 deriving Repr,ToJson,DecidableEq
def fuels (x : FuelAward) : SettlementAmount :=
 let total := x.motorDue + x.useDue + x.dieselDue
 let awardCents := if x.plaintiffWon then x.awardCents else 0
 ⟨min total awardCents,awardCents-total,total-awardCents⟩
theorem cross_credit (x : FuelAward) :
 (fuels x).offset + (fuels x).debtRemaining = x.motorDue + x.useDue + x.dieselDue ∧
 (fuels x).offset + (fuels x).back = (if x.plaintiffWon then x.awardCents else 0) := by
 simp only [fuels]; omega
def oneAward (n : Nat) : FuelAward := ⟨true,n,35000,12000,21000⟩
def periodClose (dueDay : Nat) (d : Date) :=
 months {d with day := dueDay} (if d.day ≤ dueDay then 0 else 1)
def dueAccrual (dueDay : Nat) (paid : Date) (how : Procedure.Settlement) : Option Accrual :=
 if dueDay == 0 || dueDay > 28 then none else
 let finish := match how with
 | .credit d => d
 | .refund approved notice => months (periodClose dueDay (earlier approved notice)) 1
 some ⟨California.Statute.plusDays 1 (periodClose dueDay paid),finish,true,true⟩
def timberAccrual (periodEnd : Date) (how : Procedure.Settlement) : Accrual :=
 ⟨following periodEnd 31,endInterest 31 how,true,false⟩
theorem timber_no_prior_interest (p : Date) (h : Procedure.Settlement) :
 (timberAccrual p h).refundOrCreditInterestPreviouslyImposed = false := by rfl
def railJudgment (j : JudgmentInterest) :=
 if judgmentStops j then some (j.illegallyCollected,j.paymentDay,j.selectedDay,"Annual section 19521") else none
def assignment_11577 : Article "CA:11577" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (assignee,acquiredBusiness,deemedActualPayer) := q
    disallow false false assignee acquiredBusiness deemedActualPayer)⟩
def assignment_30407 : Article "CA:30407" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (assignee,acquiredBusiness,deemedActualPayer) := q
    disallow true false assignee acquiredBusiness deemedActualPayer)⟩
def assignment_32418 : Article "CA:32418" :=
  ⟨assignment_30407.rule⟩
def assignment_43478 : Article "CA:43478" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (assignee,acquiredBusiness,deemedActualPayer) := q
    disallow true true assignee acquiredBusiness deemedActualPayer)⟩
def assignment_45708 : Article "CA:45708" :=
  ⟨assignment_43478.rule⟩
def assignment_46528 : Article "CA:46528" :=
  ⟨assignment_43478.rule⟩
def assignment_55248 : Article "CA:55248" :=
  ⟨assignment_43478.rule⟩
def assignment_8152 : Article "CA:8152" :=
  ⟨assignment_30407.rule⟩
def assignment_9175 : Article "CA:9175" :=
  ⟨assignment_11577.rule⟩
def assignment_50149 : Article "CA:50149" :=
  ⟨assignment_43478.rule⟩
def noInjunction_11571 : Article "CA:11571" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (againstStateOrOfficer,barsCollection) := q
    againstStateOrOfficer && barsCollection)⟩
def noInjunction_32411 : Article "CA:32411" :=
  ⟨noInjunction_11571.rule⟩
def noInjunction_38611 : Article "CA:38611" :=
  ⟨noInjunction_11571.rule⟩
def noInjunction_60541 : Article "CA:60541" :=
  ⟨noInjunction_11571.rule⟩
def noInjunction_8146 : Article "CA:8146" :=
  ⟨noInjunction_11571.rule⟩
def noInjunction_9171 : Article "CA:9171" :=
  ⟨noInjunction_11571.rule⟩
def noInjunction_40125 : Article "CA:40125" :=
  ⟨noInjunction_11571.rule⟩
def noInjunction_41108 : Article "CA:41108" :=
  ⟨noInjunction_11571.rule⟩
def venue_11573 : Article "CA:11573" :=
  ⟨onFacts (fun q : Bool × Recourse =>
    let (agOfficeCompetentCity,p) := q
    suitHere false agOfficeCompetentCity p)⟩
def venue_30403 : Article "CA:30403" :=
  ⟨venue_11573.rule⟩
def venue_40127 : Article "CA:40127" :=
  ⟨venue_11573.rule⟩
def venue_41110 : Article "CA:41110" :=
  ⟨venue_11573.rule⟩
def venue_50145 : Article "CA:50145" :=
  ⟨onFacts (fun q : Bool × Recourse =>
    let (agOfficeCompetentCity,p) := q
    suitHere true agOfficeCompetentCity p)⟩
def venue_8148 : Article "CA:8148" :=
  ⟨venue_50145.rule⟩
def needClaim_30402 : Article "CA:30402" :=
  ⟨asRule noClaimNoAction⟩
def needClaim_40126 : Article "CA:40126" :=
  ⟨needClaim_30402.rule⟩
def needClaim_41109 : Article "CA:41109" :=
  ⟨needClaim_30402.rule⟩
def needClaim_50144 : Article "CA:50144" :=
  ⟨needClaim_30402.rule⟩
def needClaim_8147 : Article "CA:8147" :=
  ⟨needClaim_30402.rule⟩
def noResponse_30404 : Article "CA:30404" :=
  ⟨asRule deemedDenied⟩
def noResponse_50146 : Article "CA:50146" :=
  ⟨asRule deemedDenied⟩
def noResponse_60544 : Article "CA:60544" :=
  ⟨asRule deemedDenied⟩
def noResponse_8149 : Article "CA:8149" :=
  ⟨asRule deemedDenied⟩
def noSuit_60545 : Article "CA:60545" :=
  ⟨asRule lostDemands⟩
def noSuit_8149_5 : Article "CA:8149.5" :=
  ⟨noSuit_60545.rule⟩
def noSuit_30405 : Article "CA:30405" :=
  ⟨noSuit_60545.rule⟩
def noSuit_50147 : Article "CA:50147" :=
  ⟨noSuit_60545.rule⟩
def balance_11575 : Article "CA:11575" :=
  ⟨asRule (award false)⟩
def balance_30406 : Article "CA:30406" :=
  ⟨balance_11575.rule⟩
def balance_38615 : Article "CA:38615" :=
  ⟨asRule (award true)⟩
def balance_60546 : Article "CA:60546" :=
  ⟨onFacts fuels⟩
def balance_8150 : Article "CA:8150" :=
  ⟨onFacts fuels⟩
def balance_9174 : Article "CA:9174" :=
  ⟨onFacts fuels⟩
def balance_50148 : Article "CA:50148" :=
  ⟨balance_11575.rule⟩
def interestJudgment_11576 : Article "CA:11576" :=
  ⟨onFacts railJudgment⟩
def interestJudgment_38616 : Article "CA:38616" :=
  ⟨asRule judgmentInterest⟩
def interestJudgment_55247 : Article "CA:55247" :=
  ⟨asRule judgmentInterest⟩
def interestJudgment_60547 : Article "CA:60547" :=
  ⟨asRule judgmentInterest⟩
def interestJudgment_8151 : Article "CA:8151" :=
  ⟨asRule judgmentInterest⟩
def anniversaryMonth_43455 : Article "CA:43455" :=
  ⟨onFacts (fun q : Nat × Date × Procedure.Settlement =>
    let (due,paid,how) := q
    dueAccrual due paid how)⟩
def anniversaryMonth_45655 : Article "CA:45655" :=
  ⟨anniversaryMonth_43455.rule⟩
def anniversaryMonth_55225 : Article "CA:55225" :=
  ⟨anniversaryMonth_43455.rule⟩
def accrual_38606 : Article "CA:38606" :=
  ⟨onFacts (fun q : Date × Procedure.Settlement =>
    let (endQuarter,how) := q
    timberAccrual endQuarter how)⟩
def accrual_41105 : Article "CA:41105" :=
  ⟨asRule (refundAccrual 1 31)⟩
def accrual_60524 : Article "CA:60524" :=
  ⟨accrual_41105.rule⟩
def accrual_8130 : Article "CA:8130" :=
  ⟨accrual_41105.rule⟩
def accrual_9155 : Article "CA:9155" :=
  ⟨accrual_41105.rule⟩
def accrual_40116 : Article "CA:40116" :=
  ⟨accrual_41105.rule⟩
def railDates_11555 : Article "CA:11555" :=
  ⟨onFacts (fun q : Date × Procedure.Settlement × JudgmentInterest =>
    let (due,how,j) := q
    (railJudgment j,following due 1,endInterest 31 how,"Reconcile both timing clauses before computing interest"))⟩
end TaxLaw.ExciseReimbursement
