import TaxLaw.FicaObligation

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

def abroadAgreementRows (x : WageEvent3121) : TradeRows :=
  let l := x.worker.location
  let eligible := coveredAffiliate l && ordinaryFicaCoverage x.worker x.pay.site
  let a := l.affiliate.getD ⟨false,false,0,false,false,false,0,0,0,false,false⟩
  let s := eventService x
  let owed := affiliatePrincipal s a
  let excess := a.actualCentsPaid - owed
  let active := traceIf eligible "Affiliate agreement applies"
  let share := ratioIf (effectiveAffiliate a) a.votesOrProfitsBPWhenAdded 10000

  [[active],
   [ratioIf eligible owed 100, checkIf eligible "Settle employee Additional Medicare by actual annual liability"],
   [checkIf eligible "Payment and reporting regulations"],
   [traceIf (effectiveAffiliate a) "Quarter effective through loss-of-status quarter"],
   [traceIf eligible "No voluntary termination"]] ++
  List.replicate 4 [ratioIf (eligible && a.reported) (medicalForService s) 100] ++
  [[ratioIf (eligible && !a.adjustmentUnavailable) ((owed : Int)-a.actualCentsPaid) 100],
   [ratioIf (eligible && a.adjustmentUnavailable && a.refundClaimWithinTwoYears) excess 100]] ++
  List.replicate 3 [share] ++
  [[ratioIf (effectiveAffiliate a && a.corporation) a.votesOrProfitsBPWhenAdded 10000],
   [ratioIf (effectiveAffiliate a && !a.corporation) a.votesOrProfitsBPWhenAdded 10000],
   [traceIf eligible "Separate employer for 6413"],
   [checkIf eligible "Comparable reporting regulations"]]

def specialWageRows (x : WageEvent3121) : TradeRows :=
  let job := x.worker.job
  let covered := specialEmployment job
  let wages := recognition3121 x
  let service := match job with | .uniformed s .. => some s | _ => none
  let training := match job with | .uniformed _ b .. => b | _ => false
  let member := service.any uniformed3121
  let military := service.isSome && covered
  let specified (s : Military3121) := traceIf (service == some s) "Uniformed service status"
  let travel := service.any (fun s => match s with | .orderedTravel _ => true | _ => false)
  let rotc := service.any (fun s => match s with | .rotc _ => true | _ => false)
  let leads := match job with | .crewLeader => true | _ => false
  let hired := match job with | .furnishedByLeader => true | _ => false
  let peace := match job with | .peaceCorps _ => true | _ => false
  let tips := match x.pay.source with | .tips _ => true | _ => false
  let s := x.tipsAccount
  let religion := match job with | .orderDuties c => c | _ => none
  let a := religion.getD ⟨false,0,0,false,2025,1,0⟩
  let included := religion.any orderCovered
  let past := included && a.service < 0
  let due := orderDue a

  [[traceIf military "Employment notwithstanding general exclusions"],
   [traceIf military "Employment notwithstanding general exclusions"],
   [ratioIf (military && !training) wages 100],
   [ratioIf (military && training) wages 100],
   [ratioIf (military && !training) wages 100],
   [ratioIf (military && training) wages 100],
   [traceIf member "Member under subsection (n)"],
   [specified .retired],
   [specified .fleetReserve],
   [specified .cadet],
   [traceIf (rotc && member) "Annual training at least fourteen days"],
   [traceIf travel "Directed entry or return"],
   [specified (.orderedTravel true)],
   [specified (.orderedTravel false)],
   [traceIf travel "Directed entry or return"],
   [traceIf (service == some .temporaryCoastReserve) "Outside uniformed definition"],
   [traceIf leads "Leader is employer", traceIf hired "Employee of crew leader"],
   [ratioIf peace wages 100],
   [dateIf (tips && s.isSome) ((s.map TipAccount.deemedPaidOn).getD ⟨2025,1,1⟩), checkIf tips "Unreported portion requires notice and demand for employer subtitle F date"]] ++
  List.replicate 3 [traceIf included "Irrevocable order election covers all present and future members"] ++
  [[ratioIf included wages 100],
   [ratioIf included wages 100],
   [traceIf a.vowActiveNonretired "Active nonretired member under vow of poverty"],
   [traceIf included "Election effective"],
   [traceIf (included && a.start == 0) "Beginning of filing quarter"],
   [traceIf (included && a.start == 1) "Following quarter"],
   [countIf (included && a.start < 0) (-a.start).toNat],
   [traceIf past "Member alive on first day of filing quarter"],
   [dateIf past due],
   [dateIf past due],
   [dateIf past (ISO.afterMonths due 36)],
   [traceIf true "Repealed"],
   [valueIf x.paidByOtherRelatedCommonPaymaster 0],
   [traceIf true "Repealed"]]

def qualifications3121 (x : WageEvent3121) : TradeRows :=
  let item := x.pay.source
  let wages := recognition3121 x
  let deferred := match item with
    | .nonqualifiedDeferral s v special paid => some (s,v,special,paid)
    | _ => none
  let (services,vested,special,previous) := deferred.getD (0,0,false,false)
  let ordinary := deferred.isSome && !special
  let govt := match item with | .governmentDeferral a b c => some (a,b,c) | _ => none
  let (excluded,annuity,thrift) := govt.getD (false,false,false)
  let notGov (b : Bool) := traceIf b "Outside exempt government plan definition"
  let church := match x.worker.job with | .church c => some c | _ => none
  let c := church.getD ⟨false,false,false,0,false,0,false,false⟩
  let transfer := match x.worker.job with | .international .. => specialEmployment x.worker.job | _ => false
  let l := x.worker.location
  let contract := federalContractPayroll l
  let contractCoverage := traceIf contract "Foreign contractor treated as American employer"

  [[ratioIf (alwaysFica item) wages 100],
   [ratioIf (item == .contribution401k) wages 100],
   [ratioIf (item == .salaryPickup414h) wages 100],
   [countIf ordinary (max services vested)],
   [countIf (ordinary && services ≥ vested) services],
   [countIf (ordinary && vested ≥ services) vested],
   [traceIf special "Use ordinary payment timing"],
   [valueIf (ordinary && previous) 0],
   [traceIf deferred.isSome "Deferral outside subsection (a)(5)"],
   [traceIf (govt.isSome && !(excluded || annuity || thrift)) "Exempt governmental deferral"],
   [notGov excluded],
   [notGov annuity],
   [notGov thrift],
   [traceIf (churchExempt c) "Church election applies"],
   [traceIf (c.missing6051Years ≥ 2 && c.failedToSupplyWhenRequested) "Retroactive revocation"],
   [traceIf c.churchOrSchool "Church or qualifying school"],
   [traceIf (c.churchControlledExempt && qualifiedChurch c) "Qualified controlled organization"],
   [traceIf (c.churchControlledExempt && !qualifiedChurch c) "Public sales and over 25 percent support disqualify"],
   [traceIf (c.churchControlledExempt && !qualifiedChurch c) "Public sales and over 25 percent support disqualify"],
   [valueIf (x.pay.site == .privateHome) 2800]] ++
  List.replicate 3 [traceIf transfer "Covered transfer with reemployment rights"] ++
  List.replicate 3 [traceIf transfer "Section 3581 agency and organization"] ++
  List.replicate 3 [contractCoverage] ++
  [[ratioIf contract l.commonControlBP 10000],
   [ratioIf contract l.commonControlBP 10000],
   [checkIf contract "Disregard sections 1563(a)(4) and (b)(2)"],
   [checkIf contract "Noncorporate control under regulations"],
   [traceIf contract "Parent jointly liable for resulting tax and penalties, without deduction"],
   [traceIf (coveredAffiliate l) "Affiliate agreement controls"],
   [traceIf l.certifiedEquivalentForeignTax "Foreign equivalent excludes contractor override"],
   [traceIf x.onlyForeignByTreaty "Apply totalization relief"]]


def wageCategoryRows (x : WageEvent3121) : TradeRows :=
  let s := eventService x
  wageExclusionRows x.pay (homePieceworker x.worker) (medicalForService s) (socialForService s) ++
    employmentRows3121 x ++ publicTransitRows x.worker.civil ++ abroadAgreementRows x ++
    specialWageRows x ++ medicareOnlyRows x.worker.civil ++ qualifications3121 x

def jointFicaBaseRule (k : String) (x : WageEvent3121) : Option (Resolution TaxOnEvent) := do
  guard (["US:3121"].contains k)
  let r ← priceFicaEvent x
  return .onlyWhen true r r

theorem jointFicaBase_exact (k : String) (x : WageEvent3121) (r : TaxOnEvent) :
    resolve (jointFicaBaseRule k) x = some r ↔ permits (jointFicaBaseRule k) x r :=
  prescribed_effect _ _ _

inductive WageCategoryQuestion where
  | wageCategory (facts : WageEvent3121)
  deriving Repr, ToJson, FromJson

def employmentCoveragePlan : WageCategoryQuestion → Plan TradeEffect
  | .wageCategory x => ⟨"US:3121",wageCategoryRows x⟩

abbrev employmentCoverageRule := readPlan employmentCoveragePlan
theorem employmentCoverage_cases (k : String) (x : WageCategoryQuestion) (v : Judgments TradeEffect) :
    resolve (employmentCoverageRule k) x = some v ↔ permits (employmentCoverageRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
