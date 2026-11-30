import TaxLaw.ManufacturedHomeValues
import TaxLaw.ReleaseClocks

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open California.Statute (plusDays)

inductive RebuildingReason where
  | casualty | eminentDomain | publicAcquisition | inverseJudgment | ordinary
  deriving Repr, ToJson, FromJson, DecidableEq
structure UnitWorks where
  substantialAdditionSinceLien : Bool
  alterationMajorRehabilitation : Bool
  convertedUse : Bool
  renovationToEquivalentNew : Bool
  reason : RebuildingReason
  replaced : Bool
  reconstructed : Bool
  equivalentToPrior : Bool
  timely : Bool
  priorLicenseAndRegistration18114 : Bool
  replacementSubjectToLocalTax : Bool
  comparable : Bool
  eventYear : Nat
  eventFeeCents : Nat
  priorFeeCents : Nat
  deductibleExemptionCents : Nat
  levyPPM : Nat
  portionFullCashCents : Nat
  excessOverReplacementCents : Nat
  retainedBaseCents : Nat
  completed : Bool
  deriving Repr, ToJson, FromJson
def displacedUnit (p : UnitWorks) :=
  p.priorLicenseAndRegistration18114 && p.reason != .casualty && p.reason != .ordinary
def rebuildingAfterLoss (p : UnitWorks) := p.reason == .casualty && (p.replaced || p.reconstructed)
def ordinaryUnitWorks (p : UnitWorks) :=
  p.substantialAdditionSinceLien || p.alterationMajorRehabilitation || p.renovationToEquivalentNew || p.convertedUse
def coveredUnitWorks (p : UnitWorks) :=
  if displacedUnit p && p.replaced && p.timely then false
  else if rebuildingAfterLoss p && !p.equivalentToPrior then true
  else ordinaryUnitWorks p && !(rebuildingAfterLoss p && p.equivalentToPrior && p.timely)
def unitWorksPart (p : UnitWorks) : Option Nat :=
  if !coveredUnitWorks p then some 0
  else if rebuildingAfterLoss p && !p.equivalentToPrior then
    if p.excessOverReplacementCents ≤ p.portionFullCashCents then some p.excessOverReplacementCents else none
  else some p.portionFullCashCents
def feeTarget (p : UnitWorks) :=
  let newLocal := p.priorLicenseAndRegistration18114 && p.replacementSubjectToLocalTax && p.replaced
  let eligible := (p.reason == .casualty && p.equivalentToPrior) || (displacedUnit p && p.comparable)
  SpecialAssets.feeMatch (newLocal && eligible) (displacedUnit p) p.eventYear p.eventFeeCents p.priorFeeCents
/-- For a flat ad valorem levy with a dollar exemption. Other taxes and
    exemptions require independent solution of the statutory equality. -/
def matchedUnitBase (p : UnitWorks) : Option Rat := do
  let (_,fee) ← feeTarget p
  guard (p.levyPPM > 0)
  return (fee : Rat)*1000000/p.levyPPM + p.deductibleExemptionCents
def unitWorksRows (src : String) (p : UnitWorks) : Plan RegionalEffect :=
  let row := regionalRow
  let part := unitWorksPart p
  let covered := coveredUnitWorks p
  let fee := feeTarget p
  let base := matchedUnitBase p
  let target := fun taking =>
    let yes := fee.isSome && displacedUnit p == taking
    row yes (if taking then "Match taking-year license and registration fees."
      else "Match fees for year preceding damage or destruction.") ++
    regionalAmount yes (fee.getD (0,0)).2 ++ measured (yes && base.isSome) (base.getD 0) ++
    seek (yes && base.isNone) "Determine base matching prior fees net of exemptions."
  ⟨src,[row covered "New construction.",
    row p.substantialAdditionSinceLien "Substantial addition since last lien.",
    row (p.alterationMajorRehabilitation || p.renovationToEquivalentNew || p.convertedUse) "Major rehabilitation or change of use.",
    row p.renovationToEquivalentNew "Substantial equivalent of a new manufactured home.",
    row (rebuildingAfterLoss p && p.timely && p.equivalentToPrior) "Exclude equivalent timely restoration or replacement." ++
      row (rebuildingAfterLoss p && !p.equivalentToPrior) "Only excess receives new §110.1 base." ++
      seek part.isNone "Check valuation of excess.",
    target false,
    row (displacedUnit p && p.replaced && p.timely) "Timely replacement after public taking excluded.",
    target true,
    row (covered && !p.completed) "Reappraise in-progress portion at full value each lien." ++
      row (covered && p.completed) "Reappraise entire newly constructed portion at completion. Preserve remainder." ++
      regionalAmount (covered && part.isSome && fee.isNone) (p.retainedBaseCents + part.getD 0)]⟩
def replacedUnit : UnitWorks :=
  ⟨false,true,false,true,.casualty,true,false,true,true,true,true,true,2025,48000,53000,700000,10000,11000000,800000,0,true⟩

structure SecuredUnit where
  lienOnOwnersLand : Bool
  unpaidAtDelinquentInstallment : Bool
  defaultTimeReached : Bool
  outstandingTax : Nat
  penaltyOnSecuredRoll : Nat
  costsOnSecuredRoll : Nat
  deriving Repr, ToJson, FromJson
def securedUnitRows (src : String) (p : SecuredUnit) : Plan RegionalEffect :=
  let route := LevyAuthority.lienRoute p.lienOnOwnersLand p.unpaidAtDelinquentInstallment (p.defaultTimeReached && p.outstandingTax > 0)
  ⟨src,[regionalRow true "Initially enter on secured roll under secured-roll law.",
    regionalRow route.unsecuredAuthorized "Collector may use unsecured procedures.",
    regionalRow route.transferCostsToo "Transfer to unsecured roll." ++
      regionalAmount route.transferCostsToo (p.outstandingTax+p.penaltyOnSecuredRoll+p.costsOnSecuredRoll),
    regionalRow true "Two installments available regardless of §2605 or §2700 resolution."]⟩

structure AssessmentNotice where
  before : Nat
  after : Nat
  annualInflationOnly5813 : Bool
  ratioOnly401 : Bool
  rollComplete : Date
  notified : Option Date
  hearingPeriodAndPlace : Bool
  stipulationAndRequestMethod : Bool
  personalOrRegularMailLastKnown : Bool
  deriving Repr, ToJson, FromJson
def exemptInflationNotice (p : AssessmentNotice) :=
  p.annualInflationOnly5813 && 100*p.after ≤ 102*p.before
def homeNoticeRequired (p : AssessmentNotice) :=
  p.before < p.after && !exemptInflationNotice p && !p.ratioOnly401
def homeNoticeRows (src : String) (p : AssessmentNotice) : Plan RegionalEffect :=
  let yes := homeNoticeRequired p
  let row := regionalRow
  ⟨src,[row yes "Notify assessee of increased taxable value by local roll completion." ++
      regionalAmount yes p.after ++ dueOn (yes && p.rollComplete.valid) p.rollComplete ++
      seek (yes && !paidByDate p.rollComplete p.notified) "Verify timely notice.",
    row yes "Include hearings, protest window and filing place, §1607 stipulation and how to request it." ++
      seek (yes && !(p.hearingPeriodAndPlace && p.stipulationAndRequestMethod)) "Incomplete assessment information.",
    row yes "Provide personally or by regular US mail to latest known address." ++
      seek (yes && !p.personalOrRegularMailLastKnown) "Verify delivery.",
    row true "Failure to give or receive notice does not affect assessment or tax validity.",
    row (exemptInflationNotice p) "Ordinary annual §5813 increase exception.",
    row p.ratioOnly401 "Sole change in assessment ratio excepted."]⟩
def annualNotice : AssessmentNotice := ⟨100000,102000,true,false,⟨2025,6,30⟩,none,false,false,false⟩

structure ConditionalTitle where
  qualifies18116_1 : Bool
  sale : Date
  application : Date
  taxSinceSale : Nat
  taxAttributableToCalendar2016 : Nat
  paid : Nat
  issuedUnderProgram : Bool
  deriving Repr, ToJson, FromJson
def conditionalTax (p : ConditionalTitle) : Option Nat := do
  guard (p.qualifies18116_1 && withinProgram ⟨2017,1,1⟩ ⟨2020,12,31⟩ p.application &&
    p.sale.valid && p.sale.stamp ≤ p.application.stamp)
  return min p.taxSinceSale p.taxAttributableToCalendar2016
structure UnitClearance where
  applied : Bool
  unpaidOrLikelyCents : Nat
  paidOrArrangedWithoutRegistrationHold : Bool
  writtenEscrowDemandMailed : Option Date
  demandReceived : Option Date
  nonworkingDates : List Date
  unenrolled18035 : Bool
  daysNeededToValueAndExtend : Option Nat
  issued : Option Date
  lastDue : Date
  priorExpiry : Option Date
  titleTransfer : Date
  actualCost : Nat
  forwardedToEscrow : Option Date
  asOf : Date
  contraryIssueAlterationForgeryOrUse : Bool
  conditionalTitle : Option ConditionalTitle
  deriving Repr, ToJson, FromJson
def clearanceResponseBy (p : UnitClearance) : Option Date := do
  let received ← p.demandReceived
  guard (received.valid && p.nonworkingDates.all Date.valid &&
    p.writtenEscrowDemandMailed.all (fun d => d.valid && d.stamp ≤ received.stamp))
  let n ← if p.unenrolled18035 then p.daysNeededToValueAndExtend.map (max 5) else some 5
  TraderRights.businessAfter received n p.nonworkingDates
def clearanceCloseWindow (p : UnitClearance) : Option Date := do
  let mailed ← p.writtenEscrowDemandMailed
  guard (mailed.valid && p.demandReceived.all (fun d => d.valid && mailed.stamp ≤ d.stamp))
  let normal := plusDays 30 mailed
  if p.unenrolled18035 then
    let response ← clearanceResponseBy p
    return Procedure.later normal (some response)
  return normal
def clearanceAllowsClosing (p : UnitClearance) :=
  p.asOf.valid && p.forwardedToEscrow.all Date.valid &&
    (clearanceCloseWindow p).any (fun d => d.stamp < p.asOf.stamp && !paidByDate d p.forwardedToEscrow)
def clearanceFee (p : UnitClearance) :=
  if p.titleTransfer.valid && p.priorExpiry.any (fun d => d.valid && d.stamp < p.titleTransfer.stamp)
  then p.actualCost else 0
def titleRows (src : String) (p : UnitClearance) : Plan RegionalEffect :=
  let applied := p.applied || p.demandReceived.isSome
  let clear := p.unpaidOrLikelyCents == 0 || p.paidOrArrangedWithoutRegistrationHold
  let issue := p.issued.getD p.asOf
  let duplicate := p.issued.isSome && withinProgram issue (plusDays 30 issue) p.lastDue
  let byDay := clearanceResponseBy p
  let tax := p.conditionalTitle.bind conditionalTax
  let history := tax.isSome
  let paid := history && p.conditionalTitle.any (fun t => t.paid ≥ tax.getD 0)
  let issued := history && p.conditionalTitle.any (·.issuedUnderProgram)
  let row := regionalRow
  ⟨src,[row applied "Issue regular or conditional tax clearance.",
    row (applied && clear) "Permit used-home registration and other Controller purposes. May certify no hold required.",
    row (applied && !clear) "State liability and final payment date. Follow Controller form and clearance conditions." ++
      regionalAmount (applied && !clear) p.unpaidOrLikelyCents ++ dueOn (applied && !clear && p.lastDue.valid) p.lastDue ++
      seek (applied && !clear && !p.lastDue.valid) "Check final payment date.",
    dueOn byDay.isSome (byDay.getD p.asOf) ++
      row byDay.isSome "Forward certificate to requesting escrow officer by response deadline." ++
      seek (p.demandReceived.isSome && byDay.isNone) "Check workdays and assessment time." ++
      row duplicate "Prepare additional certificate due at least 30 days after issuance." ++
      regionalAmount applied (clearanceFee p),
    row (clearanceAllowsClosing p) "Escrow may close subject to Health and Safety Code §18035(m).",
    row p.unenrolled18035 "Allow necessary assessor valuation and auditor extension working days.",
    row p.contraryIssueAlterationForgeryOrUse "Contravention of Controller requirements is a misdemeanor.",
    row history "May apply for tax liability or clearance certificate. No penalties or interest." ++
      regionalAmount history (tax.getD 0) ++ row paid "Issue tax liability certificate.",
    row issued "Record applicant as owner. Notify assessor and county agencies. No lien or seizure for amounts noted.",
    row history "Earlier owner liability and collection of pre-sale taxes, penalties and interest preserved."]⟩
def amnestyTitle : ConditionalTitle := ⟨true,⟨2014,1,1⟩,⟨2018,1,1⟩,94000,22000,22000,true⟩
def escrowRequest : UnitClearance :=
  ⟨true,91660,false,some ⟨2025,5,1⟩,some ⟨2025,5,5⟩,[],false,none,none,⟨2025,6,20⟩,
    none,⟨2025,6,20⟩,600,none,⟨2025,6,1⟩,false,none⟩
theorem loss_and_displacement_match_different_years :
    matchedUnitBase replacedUnit = some 6000000 ∧
    matchedUnitBase {replacedUnit with reason := .inverseJudgment} = some 5500000 ∧
    matchedUnitBase {replacedUnit with replaced := false, reconstructed := true} = none ∧
    unitWorksPart {replacedUnit with equivalentToPrior := false} = some 800000 ∧
    !homeNoticeRequired annualNotice ∧ homeNoticeRequired {annualNotice with after := 102001} := by decide +kernel
theorem escrow_and_old_title_limits :
    clearanceResponseBy escrowRequest = some ⟨2025,5,12⟩ ∧
    clearanceAllowsClosing escrowRequest ∧ !clearanceAllowsClosing {escrowRequest with asOf := ⟨2025,5,31⟩} ∧
    conditionalTax amnestyTitle = some 22000 ∧
    conditionalTax {amnestyTitle with application := ⟨2021,1,1⟩} = none := by decide +kernel
end TaxLaw.StateProcedureLaw
