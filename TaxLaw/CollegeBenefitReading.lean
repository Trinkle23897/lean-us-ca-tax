import TaxLaw.StudentCreditReturns
import TaxLaw.PlacementCreditReading

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw PersonalCredit
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open TaxCode.Individual

/-- Both sources describe the 2025 calculation. The later source's
    g(1) replaces the 2025 identification tests from 2026 onward.
    Its rows report that additional test separately. -/
def collegeRows (amended : Bool) (x : CollegeApplication) : CreditRows :=
  let selected := selectedEducation x
  let ok := selected.isSome
  let value := fun (f : LearningAccount → Nat) => (selected.map f).getD 0
  let students := x.learners.map (·.course)
  let opportunity := students.filter (·.election == .aotc)
  let number := fun (f : Student → Bool) => (opportunity.filter f).length
  let listed := x.learners.filter (·.course.election != .decline)
  let dependents := claimedLearners x
  let costs := (selected.map (·.expensesByAotcStudent)).getD []
  let fees := ((listed.flatMap (·.course.items)).filter current)
  let offsets := listed.flatMap fun c =>
    let pairs := c.course.items.zip (c.adjustments.getD [])
    (pairs.filter (fun p => current p.1)).map Prod.snd
  let detailed := ok && listed.all (·.adjustments.isSome)
  let bySource := fun (f : TuitionOffsets → Nat) => money detailed ((offsets.map f).sum)
  let a := value (fun r => r.taxes.americanOpportunity.toNat)
  let l := value (fun r => r.taxes.lifetimeLearning.toNat)
  let magi := value (fun r => r.magi.toNat)
  let filing := x.income.base.household.filing
  let start := (D.eduLower (filing == .mfj)).toNat
  let width := (D.eduRange (filing == .mfj)).toNat
  let eligible := listed.filter (·.course.eligibleSchoolAndClaimant)
  let filers := x.taxpayerID :: x.spouseID.toList
  let h := x.aotcHistory
  let statutory := learningAccount false x
  let instructed := learningAccount true x
  let disagreement := statutory.isSome && instructed.isSome &&
    (statutory.map (·.aotcRefund) != instructed.map (·.aotcRefund) ||
      statutory.map (·.taxes) != instructed.map (·.taxes) ||
      statutory.map (·.taxIncreaseInRefundYear) != instructed.map (·.taxIncreaseInRefundYear))
  [[money ok (a+l),requireReview (!ok) "Reconcile claimant, amounts, elections and both tax returns"],
   [money ok a],
   [money ok l],
   [money ok ((costs.map D.aotcPerStudent).sum.toNat)],
   [money ok ((costs.map (fun n => min 2000 n.toNat)).sum),rateWhen ok 10000],
   [money ok ((costs.map (fun n => min 2000 (n.toNat-2000))).sum),rateWhen ok 2500],
   [countWhen ok (number (·.priorAOTCOrHopeYears ≥ 4)),note ok "Count barred students including prior Hope elections"],
   [countWhen ok (number (·.eligibleHalfTimeDegreeInAtLeastOnePeriod))],
   [countWhen ok (number (·.completedFirstFourAtStart)),note ok "Exclude completed four years at year start"],
   [countWhen ok (number (·.felonyDrugsAtYearEnd)),note ok "Exclude the specified federal or state convictions"],
   [countWhen ok (number aotcOK)],
   [note (!opportunity.isEmpty) "Verify the enrollment requirements of HEA §484(a)(1)"],
   [rateWhen (!opportunity.isEmpty) 5000],
   [money (disallowed 2025 h) 0],
   [note (h.fraud.isSome || h.recklessNotFraud.isSome) "Determine finality and latest barred starting year"],
   [countWhen (h.fraud.any (stillBarred 10 2025)) 10],
   [countWhen (h.recklessNotFraud.any (stillBarred 2 2025)) 2],
   [money (h.earlierDeficiencyProceedings && !h.requiredEligibilityProofProvided) 0],
   [money ok (value (fun r => (D.llcTentative r.lifetimeExpenses).toNat)),money ok 10000,rateWhen ok 2000],
   [countWhen ok opportunity.length,note ok "Exclude each elected AOTC student from the lifetime pool"],
   [countWhen ok ((students.filter (fun s => s.election == .llc && s.coursesEligibleForLLC)).length)],
   [money ok (value (·.aotcRequested)),money ok (value (·.llcRequested))],
   [money ok (magi-start)],
   [money ok magi,note ok "Any negative AGI uses zero in the phaseout test"],
   [money true start],
   [money true width],
   [note ok "Restore applicable exclusions under §§911, 931 and 933"],
   [countWhen ok (students.length-listed.length)],
   [countWhen ok listed.length],
   [money ok ((fees.map (·.qualifiedTuitionRequiredFees)).sum)],
   [countWhen ok ((listed.filter (·.who == .taxpayer)).length)],
   [countWhen ok ((listed.filter (·.who == .spouse)).length)],
   [countWhen ok dependents.length],
   [countWhen ok eligible.length],
   [note ok "Sports, games and hobbies require the academic or job-skills exception"],
   [note ok "Remove nonacademic personal charges"],
   [money ok (((opportunity.flatMap (·.items)).filter current).map (·.courseMaterialsForAOTCOnly)).sum],
   [countWhen ok eligible.length],
   [note (!eligible.isEmpty) "Verify the HEA §481 institutional category"],
   [note (!eligible.isEmpty) "Verify title IV participation eligibility"],
   [countWhen amended ((listed.filter (tuitionIDs true false x)).length),
    note amended "2026 identification test only",
    countWhen (!amended) ((listed.filter (fun c => studentNumber x c.who != .missing)).length)],
   [note (amended && filers.any (· == .employmentSSNBeforeDue)) "At least one filer qualifies in 2026",
    note (!amended && filers.all (ParentLaw.academicTin false true)) "Taxpayer TIN deadline met for 2025 AOTC"],
   [countWhen amended ((dependents.filter (fun c => studentNumber x c.who == .employmentSSNBeforeDue)).length),
    countWhen (!amended) ((listed.filter (fun c => c.course.election == .aotc &&
      ParentLaw.academicTin false true (studentNumber x c.who))).length)],
   [countWhen true ((listed.filter (fun c => c.course.election == .aotc && !c.einForEverySchool)).length),
    note true "A missing institution EIN bars AOTC"],
   [note amended "Employment-authorized SSN issued by the extended due date under §24(h)(7)"],
   [money ok ((fees.map (·.exemptAidRefundsAndOtherUses)).sum)],
   [bySource (·.scholarship117)],
   [bySource (·.armedForcesAllowance)],
   [bySource (·.otherTaxFreePayments),note ok "Exclude gifts, bequests, devises and inheritances from tax-free aid"],
   [note x.claimedOnAnotherReturn "Credit follows the person claiming the §151 dependent"],
   [money x.claimedOnAnotherReturn 0],
   [countWhen ok dependents.length,note (!dependents.isEmpty) "Attribute payments to the claimant"],
   [countWhen ok ((dependents.filter (·.course.timelyIdsAnd1098TOrException)).length)],
   [countWhen ok ((fees.filter (·.forLearningPeriodStarting.year == 2026)).length)],
   [bySource (·.expenseDeducted)],
   [money (filing == .mfs) 0],
   [money (!x.residentFullYearOr6013Election) 0],
   [countWhen ok ((listed.filter (·.course.timelyIdsAnd1098TOrException)).length)],
   [note true "Former subsection (h) repealed"],
   [money ok (value (·.aotcRefund)),rateWhen true 4000,
    money disagreement ((statutory.map (·.aotcRefund)).getD 0),
    money disagreement ((instructed.map (·.aotcRefund)).getD 0),
    requireReview disagreement "Compare §1(g) and Form 8863 at half support and verify any late LLC student TIN"],
   [money ok (value (·.taxIncreaseInRefundYear))]]

def gpoCollegeRows (x : CollegeApplication) : CreditRows :=
  gpoFamilyRows
    [0,0,1,2,3,3,3,4,5,6,6,6,7,7,8,8,9,9,10,10,11,12,13,
     13,13,13,14,14,15,16,17,17,18,18,18,19,19,19,20,20,21,21,21,22,23,24,
     25,26,26,27,27,28,28,29,29,29,30,31,32,33,34,34,35,35,36,36,37,37,38,
     39,40,40,40,40,42,42,42,41,41,43,43,45,45,46,47,48,49,49,50,51,52,53,
     53,54,54,55,55,56,56,57,57,58,59,59,60,60]
    (collegeRows false x)

inductive HigherLearningQuery where
  | collegeStudy (x : CollegeApplication)
  | collegeBefore (x : CollegeApplication)
  deriving Repr, ToJson, FromJson

def educationalPlan : HigherLearningQuery → Plan CreditEffect
  | .collegeStudy x => ⟨"US:25A",collegeRows true x⟩
  | .collegeBefore x => ⟨"US:25A@GPO2024",gpoCollegeRows x⟩

abbrev educationTermsRule := readPlan educationalPlan

theorem educationTerms_cases (k : String) (x : HigherLearningQuery) (v : Judgments CreditEffect) :
    resolve (educationTermsRule k) x = some v ↔ permits (educationTermsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
