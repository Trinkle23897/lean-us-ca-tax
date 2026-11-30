import TaxLaw.ProfessionalItemization
import TaxLaw.GeneralDependency

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open OrdinaryBase (Authority Purpose152)
open ParentLaw (Claim152 Priority)
open PersonalCredit (MissingChild)

/-- Custodian and other support in the release are already identified.
    Supply nights for the claimant and the other parent in that order.
    The alternative day test is for the regulatory night-worker rule. -/
structure CustodyShare where
  parents : OrdinaryBase.TwoParents
  instrument : OrdinaryBase.CustodyBasis
  nightsHere : Nat
  nightsThere : Nat
  agiThere : Int
  nightWorkerDayResult : Option Bool := none
  deriving Repr, ToJson, FromJson

structure DependencyStudy where
  year : Nat
  claim : Claim152
  agency : Authority
  use : Purpose152 := .dependency
  scholarshipSeparatelyRemoved : Nat := 0
  sources : Option ParentLaw.SourcesOfSupport := none
  custody : Option CustodyShare := none
  missing : Option MissingChild := none
  specialFullYearRecordsVerified : Bool := false
  deriving Repr, ToJson, FromJson

def currentCustodian152 (q : DependencyStudy) (k : CustodyShare) :=
  OrdinaryBase.custodianA k.nightsHere k.nightsThere q.claim.priority.adjustedGross
    k.agiThere k.nightWorkerDayResult

def protected152 (q : DependencyStudy) :=
  (q.missing.map (fun v => OrdinaryBase.protection v q.claim.family q.use)).getD (false,false)

def completeStudy152 (q : DependencyStudy) :=
  let x := q.claim
  let special := q.missing.isSome || q.custody.isSome
  let record := if special then q.specialFullYearRecordsVerified
                else x.verifiedFullYearRecordsNoReleaseOrSpecialAbsence
  let checked := ParentLaw.completeRecord {x with verifiedFullYearRecordsNoReleaseOrSpecialAbsence := record}
  checked && (q.year==2025 || q.year==2026) &&
    OrdinaryBase.scholarshipSupport x.family x.study q.scholarshipSeparatelyRemoved==0 &&
    q.sources.all (fun s => ParentLaw.paidSupport s==x.support.mine) &&
    q.missing.all (fun m => m.yearBegin==q.year && m.togetherBefore≤m.priorDays) &&
    q.custody.all (fun p => q.year==2025 && x.priority.parent &&
      OrdinaryBase.directChild x.family && (currentCustodian152 q p).isSome &&
      p.nightsHere+p.nightsThere≤365 &&
      OrdinaryBase.forChild p.parents.custodian+OrdinaryBase.forChild p.parents.other+
        p.parents.nonparentSupport==x.support.total && p.parents.daysEitherHadLegalCustody≤365 &&
      (if currentCustodian152 q p == some true then OrdinaryBase.forChild p.parents.custodian
       else OrdinaryBase.forChild p.parents.other)==x.support.mine)

def transferFor152 (q : DependencyStudy) :=
  (q.use == .dependency || q.use == .childCredit) &&
    q.custody.any (fun k => OrdinaryBase.transfers152 k.parents k.instrument)

def receivedClaim (q : DependencyStudy) :=
  transferFor152 q && q.custody.any (fun k => currentCustodian152 q k == some false)

def incomeTest152 (q : DependencyStudy) :=
  ParentLaw.testIncome q.claim.earnings < (if q.year==2025 then 5200 else 5300) |> decide

def childOutsidePriority (q : DependencyStudy) :=
  let x := q.claim
  OrdinaryBase.basicChild x.family
    (x.daysSharingPrincipalAbode≥183 || (protected152 q).1 || receivedClaim q)
    (OrdinaryBase.qualifyingAge x.age x.youngerThanEither x.study x.earnings.disability)
    x.selfSupport x.support.total x.context.subjectReturnSameCalendarYear

def relativeWithAgreement (q : DependencyStudy) :=
  let x := q.claim
  (protected152 q).2 ||
   (!x.qualifyingChildOfAnother && incomeTest152 q && OrdinaryBase.linkQR x.family x.common &&
    (2*x.support.mine>x.support.total || PersonalCredit.multiple x.support || receivedClaim q))

def dependent152 (q : DependencyStudy) : Option (Bool × Bool) :=
  let x := q.claim
  if !completeStudy152 q then none
  else if !OrdinaryBase.sharedExceptions q.agency x.context x.family x.common ||
          (transferFor152 q && !receivedClaim q) then some (false,false)
  else if childOutsidePriority q then
    if receivedClaim q then some (true,false)
    else (ParentLaw.tiebreak x.priority).map (fun wins => (wins,false))
  else some (false,relativeWithAgreement q)

theorem dependent_branches_exclusive (q : DependencyStudy) :
    dependent152 q ≠ some (true,true) := by
  simp only [dependent152]
  split
  · simp
  split
  · simp
  split
  · split
    · simp
    cases ParentLaw.tiebreak q.claim.priority <;> simp
  · simp

def competingClaim (p : Priority) : Nat :=
  match p.competition with
  | .parentAgainstParent m n _ => if m==n then 29 else 28
  | .parentAgainstNonparent => 25
  | .nonparents _ => 26
  | .eligibleParentsDecline _ => 30
  | .uncontested => 0

def child152Lines (q : DependencyStudy) : List EstimateLine :=
  let x := q.claim
  let result := dependent152 q
  let win := result.getD (false,false)
  let valid := result.isSome
  let b := x.context
  let refund := q.agency == .pub501
  let adopted := OrdinaryBase.adoptionException b x.family x.common
  let winner := fun a => taxLine (valid && a) "Claim succeeds."
  let test := fun a => taxLine (valid && a) "Condition met."
  let deny := fun a => taxLine (valid && a) "Claim barred."
  let edge := competingClaim x.priority
  let priority := fun a => winner (win.1 && !receivedClaim q && a)
  let age := OrdinaryBase.qualifyingAge x.age x.youngerThanEither x.study x.earnings.disability
  [winner (win.1 || win.2) ++ deny (!(win.1 || win.2)) ++
     missingEstimate (!valid) "Reconcile support, nights, disqualifications and any unresolved tie." ++
     missingEstimate (!ParentLaw.consistentRule x) "Check the Pub. 501 refund-only exception against §152(b).",
   winner win.1,winner win.2,test (OrdinaryBase.sharedExceptions q.agency b x.family x.common),
   deny (b.filerOrJointSpouseClaimableInSameBeginningCalendarYear &&
    !(refund && b.allSuchOthersFileOnlyForWithholdingOrEstimatedRefund)),
   deny (b.subjectReturnSameCalendarYear != .noJoint &&
    !(refund && b.subjectReturnSameCalendarYear == .onlyWithholdingOrEstimatedRefund)),
   deny (!b.citizenNationalOrResidentUSCanadaMexico && !adopted),test adopted,test (OrdinaryBase.lawfulMember x.common),
   test b.filerCitizenOrNational,winner win.1,test (childOutsidePriority q),test (OrdinaryBase.linkQC x.family),
   test (x.daysSharingPrincipalAbode≥183 || (protected152 q).1 || receivedClaim q),test age,
   test (2*x.selfSupport≤x.support.total),test (b.subjectReturnSameCalendarYear != .otherJoint),
   test (OrdinaryBase.linkQC x.family),test (OrdinaryBase.childLineOK x.family),
   test (OrdinaryBase.siblingOK x.family),test age,test (x.youngerThanEither && x.age<19),
   test (x.youngerThanEither && x.age<24 && OrdinaryBase.studying x.study),
   test (OrdinaryBase.permanent22 x.earnings.disability),priority (edge>0),priority (edge==25),priority (edge==26),
   priority (edge==28 || edge==29),priority (edge==28),priority (edge==29),priority (edge==30)]

def relative152Lines (q : DependencyStudy) : List EstimateLine :=
  let x := q.claim
  let result := dependent152 q
  let eligible := (result.getD (false,false)).2
  let s := x.support
  let w := x.earnings
  let relation := OrdinaryBase.linkQR x.family x.common
  let checked := result.isSome
  let test := fun a => taxLine (checked && a) "Condition met."
  let kind := fun i => test (OrdinaryBase.bloodQR x.family == i)
  let allocated := PersonalCredit.multiple s
  let spousal := fun (cond : OrdinaryBase.SpousalPayment → Bool) =>
     test (q.sources.any (fun b => cond b.payment))
  [test eligible,test eligible,test relation,test (incomeTest152 q) ++ baseLine checked (ParentLaw.testIncome w),
   test (2*s.mine>s.total || allocated || receivedClaim q),
   test (!childOutsidePriority q && !x.qualifyingChildOfAnother),test relation,
   kind 38,kind 39,kind 40,kind 41,kind 42,kind 43,kind 44,
   test (OrdinaryBase.householdOnly x.common),test allocated,test (OrdinaryBase.noMajority s),
   test (2 * PersonalCredit.groupTotal s>s.total),test (10*s.mine>s.total),test (OrdinaryBase.waivers152 s),
   baseLine (checked && ParentLaw.disregard w) w.amountAtWorkshop,
   test w.medicalPurposePrincipal,test w.solelyFromIncidentalActivity,
   test (w.disabilityTrainingAtSchool && ParentLaw.approvedOperator w.manager),
   test w.disabilityTrainingAtSchool,test (ParentLaw.approvedOperator w.manager),
   baseLine checked s.mine,baseLine (checked && q.sources.any (fun p => OrdinaryBase.alimony152 p.payment)) 0,
   baseLine (checked && q.sources.any (·.childOfRemarriedParent)) s.mine,spousal OrdinaryBase.alimony152,
   spousal (·.forSpouseUnder121d3CInstrument),spousal OrdinaryBase.validHouseholds,
   spousal (fun a => !a.liabilityAfterDeathIncludingSubstitute)]

end TaxLaw.IncomeDeductionsLaw
