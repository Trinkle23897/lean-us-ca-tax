import TaxLaw.SupportPriorityAndCustody

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

def custody152Lines (q : DependencyStudy) : List EstimateLine :=
  let checked := completeStudy152 q
  let pay := fun (test : CustodyShare → Bool) =>
    taxLine (checked && q.custody.any test) "Custody condition met."
  let now := fun (test : OrdinaryBase.ReleaseDocument → Bool) => pay fun p =>
    match p.instrument with | .current d => test d | _ => false
  let prior := fun (test : OrdinaryBase.OldOrder → OrdinaryBase.CostParent → Bool) => pay fun p =>
    match p.instrument with | .prior w => test w p.parents.other | _ => false
  let route := fun form => pay (fun p => p.parents.separated==form)
  let identified := checked && q.custody.any (fun p => currentCustodian152 q p == some true)
  let coOwn := (q.custody.map (fun k => OrdinaryBase.forChild k.parents.other)).getD 0
  [taxLine (checked && receivedClaim q) "Transfer the dependency test to the noncustodial parent.",
   pay (fun k => OrdinaryBase.forChild k.parents.custodian + OrdinaryBase.forChild k.parents.other >
                    k.parents.nonparentSupport),route .decree,route .writtenAgreement,route .apartLastSixMonths,
   pay (fun k => k.parents.daysEitherHadLegalCustody≥183),
   now OrdinaryBase.attached152,now OrdinaryBase.signed8332,now (·.attachedThisYear),
   prior OrdinaryBase.oldRelease,prior (fun w _ => OrdinaryBase.oldInstrument w),
   prior (fun _ a => OrdinaryBase.forChild a≥600),baseLine (checked && q.custody.isSome) coOwn,
   prior (fun w _ => OrdinaryBase.oldInstrument w),prior (fun w _ => w.executionYear<1985),
   prior (fun w _ => w.givesOther151OnJanuary11985AndThisYear),
   prior (fun w _ => !w.modifiedToDisapplyAfter1984),
   pay (fun k => (currentCustodian152 q k).isSome),
   taxLine identified "Custodial parent.",taxLine (checked && q.custody.isSome && !identified) "Noncustodial parent.",
   taxLine (checked && q.custody.any (·.parents.multipleSupportInstead)) "Multiple support displaces the transfer.",
   pay (fun k => k.parents.other.remarried || k.parents.custodian.remarried)]

def familyProofs152 (q : DependencyStudy) : List EstimateLine :=
  let f := q.claim.family
  let study := q.claim.study
  let on := completeStudy152 q
  let test := fun a => taxLine (on && a) "Condition met."
  let direct := OrdinaryBase.directChild f
  let foster := match f with
    | .childLine p 0 => OrdinaryBase.fosterChild p | _ => false
  let half := match f with | .siblingLine .half _ => true | _ => false
  let student := OrdinaryBase.studying study
  let deemed := protected152 q
  let home := fun b => taxLine (on && deemed.1 && b) "Principal home test deemed met."
  let relative := taxLine (on && deemed.2) "Deem qualifying relative."
  let presumed := test (q.missing.any (·.nonFamilyKidnappingPresumedByAuthorities))
  [test direct,test direct,test (direct && !foster),test foster,test (OrdinaryBase.adopted152 f),test foster,
   numbers on (OrdinaryBase.studyMonths study).length ++ test student,
   numbers on study.fullTimeAt170b1Aii.eraseDups.length,
   numbers on study.fullTimeInstitutionalFarmWithQualifyingSupervision.eraseDups.length,
   taxLine (on && q.claim.common.violatesLocalLaw) "Disallow household membership.",test half,
   test (direct && student),test direct,test student,baseLine (on && direct && student) q.scholarshipSeparatelyRemoved,
   home true,presumed,test (q.missing.any (fun m => 2*m.togetherBefore>m.priorDays)),home true,
   home (OrdinaryBase.coveredAbode q.use),home (q.use == .dependency),home (q.use == .childCredit),
   home (q.use == .filingStatus),home (q.use == .earnedCredit),
   relative,presumed,test (q.missing.any (·.wasRelativeBefore)),relative,
   taxLine (on && q.missing.any (fun m => m.yearTurns18<q.year ||
             m.deathDeterminationYear.any (·<q.year))) "Deeming period ended.",
   taxLine (on && q.custody.any (fun k => OrdinaryBase.bothMedical213 k.parents)) "Apply §213(d)(5)." ++
   taxLine (on && q.custody.any (fun k => OrdinaryBase.both105b132hSufficient k.parents k.instrument))
      "Apply §§105(b) and 132(h)(2)(B)."]

def dependencyRows (q : DependencyStudy) :=
  child152Lines q ++ relative152Lines q ++ custody152Lines q ++ familyProofs152 q

def parentAtLimit (year amount : Nat) : DependencyStudy :=
  let record := ParentLaw.sharedParent 1001
  let earnings := {record.earnings with otherGross := amount}
  {year := year,claim := {record with earnings := earnings},agency := .pub501}

theorem parent_income_change :
    let old := parentAtLimit 2025 5200
    dependent152 old = ParentLaw.dependency152 old.claim ∧
    dependent152 old = some (false,false) ∧
    dependent152 (parentAtLimit 2026 5299) = some (false,true) ∧
    dependent152 (parentAtLimit 2026 5300) = some (false,false) := by decide +kernel

def studentAndRefund (a : OrdinaryBase.Authority) : DependencyStudy :=
  let record := ParentLaw.studyingAway [1,2,3,4,5,5]
  let c := {record.context with subjectReturnSameCalendarYear := .onlyWithholdingOrEstimatedRefund}
  {year := 2025,claim := {record with context := c},agency := a,scholarshipSeparatelyRemoved := 18000}

theorem both_joint_return_readings :
    dependent152 (studentAndRefund .literal) = some (false,false) ∧
    dependent152 (studentAndRefund .pub501) = some (true,false) := by decide +kernel

theorem dependency_subdivision_sizes (q : DependencyStudy) :
    [(child152Lines q).length,(relative152Lines q).length,(custody152Lines q).length,
     (familyProofs152 q).length] = [31,33,22,30] := by rfl

end TaxLaw.IncomeDeductionsLaw
