import TaxLaw.VoidAssessment
import TaxLaw.CorrectingCountyRolls

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
structure ConstructionStay where
  installmentDue : Date
  applicationFiled : Date
  annualProof214gWith254 : Bool
  creditLetter : Bool
  housingAwardNotice : Bool
  construction214_2 : Bool
  disallowedByAssessor : Bool
  developedFor214g : Bool
  totalAdValorem : Nat
  excludedProrated : Nat
  routineCommunication : Bool
  deriving Repr, ToJson, FromJson
def stayInstallment (p : ConstructionStay) :=
  let ok := paidByDate p.installmentDue (some p.applicationFiled) &&
    RollRepair.welfare ⟨p.installmentDue,p.applicationFiled,p.annualProof214gWith254,p.creditLetter || p.housingAwardNotice,
      p.construction214_2,true,p.disallowedByAssessor,p.developedFor214g⟩
  if ok then p.totalAdValorem-p.excludedProrated else 0
def constructionStayRows (src : String) (p : ConstructionStay) : Plan RegionalEffect :=
  let covered := stayInstallment p
  let ok := covered>0
  let limit := Procedure.months p.applicationFiled 48
  ⟨src,[regionalRow ok "No interest, penalties or collection on eligible portion." ++ regionalAmount true covered,
    parcelTest p.annualProof214gWith254,parcelTest (p.creditLetter || p.housingAwardNotice),parcelTest p.construction214_2,
    regionalRow true "Outside stay." ++ regionalAmount true (p.totalAdValorem-covered),
    regionalRow true "Exclude ineligible improvements and units without required lower or very-low income restriction." ++
      regionalAmount true p.excludedProrated,parcelTest p.disallowedByAssessor,
    dueOn p.applicationFiled.valid limit ++ parcelTest (!p.developedFor214g && p.installmentDue.stamp>limit.stamp),
    regionalRow ok "Verify annually. Collector lists properties for assessor.",
    regionalRow p.disallowedByAssessor "Give §254.5(c)(2) notice and copy to collector on annual list.",
    regionalRow p.routineCommunication "Bills, deficiency notices and routine communications excluded from collection.",
    startsOn true ⟨2025,12,10⟩ ++ dueOn true ⟨2031,4,10⟩]⟩
def housingStay : ConstructionStay :=
  ⟨⟨2029,12,10⟩,⟨2025,12,10⟩,true,false,true,true,false,false,920000,230000,true⟩
theorem welfare_four_year_limit :
    stayInstallment housingStay = 690000 ∧
    stayInstallment {housingStay with installmentDue := ⟨2029,12,11⟩} = 0 := by decide +kernel

structure OfficerLevyError where
  satisfactoryEvidenceFromOfficer : Bool
  officerCausedError : Bool
  validUnfinishedProcedure : Option Date
  delinquency : Date
  rollOrAbstractCorrection : Date
  correctedAmountPaid : Option Date
  resultingCharges : Nat
  charterCounty : Bool
  population : Nat
  transferResolutionCoversAct : Bool
  auditorApproved : Bool
  deriving Repr, ToJson, FromJson
def uncompletedProcedure (p : OfficerLevyError) :=
  p.validUnfinishedProcedure.any (fun d => d.valid && p.delinquency.valid && d.stamp<p.delinquency.stamp)
def chargeCancelRequired (p : OfficerLevyError) :=
  p.satisfactoryEvidenceFromOfficer && (p.officerCausedError || uncompletedProcedure p) &&
    p.correctedAmountPaid.any (withinProgram p.rollOrAbstractCorrection (California.Statute.plusDays 30 p.rollOrAbstractCorrection))
def officerChargeRows (src : String) (p : OfficerLevyError) : Plan RegionalEffect :=
  let transferred := p.charterCounty && p.population>1300000 && p.transferResolutionCoversAct && p.auditorApproved
  let cancel := chargeCancelRequired p
  if src=="4985.1" then ⟨src,[regionalRow transferred "Collector performs transferred auditor duties.",
    regionalRow (transferred && cancel) "Collector reports cancellations as prescribed by auditor."]⟩
  else ⟨src,[regionalRow cancel "Cancel delinquency and redemption penalties, cost, interest and redemption fee." ++
    regionalAmount cancel p.resultingCharges,parcelTest p.officerCausedError,
    parcelTest (uncompletedProcedure p) ++ dueOn p.rollOrAbstractCorrection.valid (California.Statute.plusDays 30 p.rollOrAbstractCorrection)]⟩
def erroneousCharge : OfficerLevyError :=
  ⟨true,true,none,⟨2025,8,31⟩,⟨2025,9,11⟩,some ⟨2025,10,11⟩,52000,true,1300001,true,true⟩
theorem error_still_requires_payment :
    chargeCancelRequired erroneousCharge = true ∧
    chargeCancelRequired {erroneousCharge with correctedAmountPaid := none} = false := by decide +kernel
def delinquencyWaiverRows (src : String) (p : RollRepair.LocalEvent) : Plan RegionalEffect :=
  let valid := paidByDate p.lookedAt (some p.late) && p.fullPrincipalPaid.all (fun d => paidByDate p.lookedAt (some d))
  let ok := valid && p.causeAndEvidenceDeterminationEstablished && RollRepair.canCancel p
  let day := RollRepair.limitDay p.late p.reason
  let payment := fun b => dueOn (b && day.any Date.valid) (day.getD p.late)
  let ordinary := match p.reason with | .ordinary .. => true | _ => false
  let mistake := match p.reason with | .inadvertent _ => true | _ => false
  let court := match p.reason with | .courtOrder => true | _ => false
  let (shelter,issuer,enforce,stay) := match p.reason with | .shelter _ a b c => (true,a,b,c) | _ => (false,false,false,false)
  let (site,began,order) := match p.reason with | .chiquita _ a b => (true,a,b) | _ => (false,false,false)
  ⟨src,[regionalRow ok "Auditor or collector may cancel resulting charges." ++
      regionalAmount ok (if p.canceledByAuditorOrCollector then 0 else p.charges),
    parcelTest (ok && ordinary) ++ payment ordinary,parcelTest (ok && mistake) ++ payment mistake,parcelTest (ok && court),
    parcelTest (ok && shelter) ++ payment shelter,parcelTest (issuer && enforce && stay),parcelTest issuer,parcelTest enforce,parcelTest stay,
    parcelTest (ok && site) ++ payment site,parcelTest (began && order),parcelTest began,parcelTest order]⟩
def countyHardship : RollRepair.LocalEvent :=
  ⟨⟨2025,12,10⟩,⟨2030,6,30⟩,.chiquita true true true,some ⟨2030,6,30⟩,true,true,20000,.noPlan,false,true,28000⟩

structure LevyCancellation where
  duplicate : Bool
  errorOrIllegal : Bool
  reduced4876 : Bool
  nonexistentLienDate : Bool
  improvement : Bool
  publicAnnexationAfterLien : Bool
  acquisition5081 : Bool
  excessAfter469 : Bool
  provenAmount : Nat
  requiredExemptionProcedureMet : Bool
  countyForCity : Bool
  writtenCityConsent : Bool
  unrescindedCouncilResolution : Bool
  enrolled : Date
  collected : Option Date
  initiated : Date
  stateAssessed : Bool
  collectorRecommends : Bool
  costUnjustified : Bool
  auditorCanceledSmallBill : Bool
  nonpaymentChargesAndAssessments : Nat
  includedImprovementBonds : Nat
  deriving Repr, ToJson, FromJson
def levyCancellationRows (src : String) (p : LevyCancellation) : Plan RegionalEffect :=
  let city := p.writtenCityConsent || p.unrescindedCouncilResolution
  let consent := !p.countyForCity || city
  let valid := paidByDate p.initiated (some p.enrolled) && p.collected.all (fun d => paidByDate d (some p.enrolled))
  let delayed := p.collected.any fun d => d.stamp>(Procedure.months p.enrolled 48).stamp
  let limit := California.Statute.plusDays 120 (p.collected.getD p.enrolled)
  let timely := !delayed || paidByDate limit (some p.initiated)
  let grounds := [p.duplicate,p.errorOrIllegal && consent,p.reduced4876,p.nonexistentLienDate,
    p.publicAnnexationAfterLien,p.acquisition5081,p.excessAfter469]
  let can := valid && timely && grounds.any id && p.requiredExemptionProcedureMet && p.provenAmount>0
  let small := p.collectorRecommends && p.costUnjustified
  let state := p.stateAssessed && p.provenAmount>0 && (p.duplicate || p.errorOrIllegal || (p.nonexistentLienDate && p.improvement))
  if src=="4986.8" then ⟨src,[regionalRow small "Auditor may cancel uneconomic bill.",
    regionalRow (small && p.auditorCanceledSmallBill) "May cancel resulting charges and special assessments excluding improvement bonds." ++
      regionalAmount (small && p.auditorCanceledSmallBill) (p.nonpaymentChargesAndAssessments-p.includedImprovementBonds)]⟩
  else if src=="5011" then ⟨src,[regionalRow state "Board may cancel proven portion of assessment." ++ regionalAmount state p.provenAmount,
    parcelTest p.duplicate,parcelTest p.errorOrIllegal,parcelTest (p.nonexistentLienDate && p.improvement)]⟩
  else ⟨src,[regionalRow can "Auditor shall cancel proven portion of levy, penalty or cost." ++ regionalAmount can p.provenAmount] ++
    grounds.map parcelTest ++ [regionalRow (p.countyForCity && p.errorOrIllegal && !city) "Obtain written city consent or council authorization for error ground.",
      dueOn (valid && delayed) limit]⟩
def lateCollectedLevy : LevyCancellation :=
  ⟨true,false,false,false,false,false,false,false,800,true,true,false,false,⟨2020,7,1⟩,some ⟨2025,1,5⟩,
    ⟨2025,5,5⟩,true,true,true,true,950,300⟩
end TaxLaw.StateProcedureLaw
