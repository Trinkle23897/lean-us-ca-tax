import TaxLaw.TwoSchoolCredits
import TaxLaw.PersonalLimitAccount

namespace TaxLaw.BusinessCreditsLaw
open Lean
open TaxCode.Individual
open PersonalCredit (Student)
open ParentLaw (Dating)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect Resolution)

/-- Statement received, or 1098-T exception satisfied. Tuition, fees
    and materials in Student are academic amounts after classifying
    required fees and excluded personal costs. Optional offsets audit
    the excluded amount already entered for each academic period. -/
structure TuitionOffsets where
  scholarship117 : Nat
  armedForcesAllowance : Nat
  otherTaxFreePayments : Nat
  expenseDeducted : Nat
  refundBeforeFiling : Nat
  deriving Repr, ToJson, FromJson
def tuitionOffsetTotal (p : TuitionOffsets) :=
  p.scholarship117+p.armedForcesAllowance+p.otherTaxFreePayments+p.expenseDeducted+p.refundBeforeFiling

inductive WhoseEducation where
  | taxpayer | spouse | dependent (studentID : Dating)
  deriving DecidableEq, Repr, ToJson, FromJson

structure CourseClaim where
  who : WhoseEducation
  course : Student
  einForEverySchool : Bool
  adjustments : Option (List TuitionOffsets) := none
  /-- Later relief allocated to the 2025 credit pool after any valid
      first-quarter allocation election. Tax is for the year received. -/
  refundAfterFiling : Nat := 0
  deriving Repr, ToJson, FromJson

structure StudentSupport where
  age : Nat
  parentAlive : Bool
  fullTimeStudent : Bool
  earned911 : Nat
  totalSupportExcludingApplicableScholarships : Nat
  deriving Repr, ToJson, FromJson

inductive LearningReading where
  | requireAgreement | statutory | formInstructions
  deriving DecidableEq, Repr, ToJson, FromJson

/-- The joint return tests both filers' TINs for AOTC. The separate
    2026 comparison follows the IRS's one-spouse employment SSN
    interpretation. Only the 2025 facts enter the tax calculation. -/
structure CollegeApplication where
  income : Personal.Input
  taxpayerID : Dating
  spouseID : Option Dating
  learners : List CourseClaim
  support : StudentSupport
  claimedOnAnotherReturn : Bool := false
  residentFullYearOr6013Election : Bool
  aotcHistory : PersonalCredit.Denied := FilingCredit.clear
  interpretation : LearningReading := .requireAgreement
  incomeIDsAndDisjointCostsVerified : Bool
  payments : Option Payments.Prepaid := none
  deriving Repr, ToJson, FromJson

def studentNumber (x : CollegeApplication) : WhoseEducation → Dating
  | .taxpayer => x.taxpayerID
  | .spouse => x.spouseID.getD .missing
  | .dependent id => id

def tuitionIDs (amended instructions : Bool) (x : CollegeApplication) (c : CourseClaim) :=
  let a := c.course.election == .aotc
  let filers := x.taxpayerID :: x.spouseID.toList
  let student := studentNumber x c.who
  let prior := filers.all (ParentLaw.academicTin false a) && ParentLaw.academicTin false (a || instructions) student
  let work := ParentLaw.academicTin true a
  let newTest := filers.all (· != .missing) && filers.any work &&
    (c.who == .taxpayer || c.who == .spouse || work student)
  (!a || c.einForEverySchool) && (if amended then newTest else prior)

def studentRefundBar (instructions joint : Bool) (s : StudentSupport) :=
  let atBoundary := s.age ≥ 18 && 2*s.earned911 == s.totalSupportExcludingApplicableScholarships
  !joint && s.parentAlive && Family.ageSupport s.age s.earned911 s.totalSupportExcludingApplicableScholarships s.fullTimeStudent &&
    !(instructions && atBoundary)

def reconciledTuition (c : CourseClaim) :=
  let fees := c.course.items
  let relevant := fun (p : PersonalCredit.Fees) =>
    p.qualifiedTuitionRequiredFees+(if c.course.election == .llc then 0 else p.courseMaterialsForAOTCOnly)
  fees.all (fun p => p.forLearningPeriodStarting.valid && p.exemptAidRefundsAndOtherUses ≤ relevant p) &&
    c.adjustments.all (fun os => os.map tuitionOffsetTotal == fees.map (·.exemptAidRefundsAndOtherUses)) &&
    c.refundAfterFiling ≤ (fees.map (fun p => PersonalCredit.netFees p (c.course.election != .llc))).sum

def collegeApplicationReady (x : CollegeApplication) :=
  let h := x.income.base.household
  let people := x.learners.map (·.who)
  let timelySSN := fun n => n == Dating.employmentSSNBeforeDue
  let keys := x.learners.map (·.course.key)
  x.incomeIDsAndDisjointCostsVerified && x.support.age == h.head.age && FilingCredit.validHistory x.aotcHistory &&
    x.income.elections.headEmploymentSSN == timelySSN x.taxpayerID &&
    x.income.credits.headStudent == x.support.fullTimeStudent &&
    x.spouseID.all (fun n => x.income.elections.spouseEmploymentSSN == timelySSN n) &&
    x.spouseID.isSome == (h.filing == .mfj) && h.qualifiedTuition.isEmpty &&
    x.income.credits.lifeLearningExpenses == 0 && !x.income.credits.limitedAOTCRefund &&
    keys.eraseDups.length == keys.length && people.count .taxpayer ≤ 1 &&
    people.count .spouse ≤ (if x.spouseID.isSome then 1 else 0) &&
    x.learners.all reconciledTuition

def claimedLearners (x : CollegeApplication) :=
  x.learners.filter (fun c => c.course.election != .decline &&
    c.who != .taxpayer && c.who != .spouse)

def dependentsOnCollegeReturn (x : CollegeApplication) (kin : Option (List Kin.Qualifications)) : Bool :=
  let learners := claimedLearners x
  match kin with
  | none => learners.length ≤ x.income.base.household.dependents.length
  | some people => learners.all (fun c => people.any (fun p => p.dependent && p.key == c.course.key &&
      p.social == (studentNumber x c.who == .employmentSSNBeforeDue)))

def collegePools (instructions later : Bool) (x : CollegeApplication) : List Int × Nat :=
  let eligible := !x.claimedOnAnotherReturn && x.residentFullYearOr6013Election
  let denied := PersonalCredit.disallowed 2025 x.aotcHistory
  let parts := x.learners.map fun c =>
    let s := {c.course with
      eligibleSchoolAndClaimant := eligible && c.course.eligibleSchoolAndClaimant && tuitionIDs false instructions x c}
    let p := PersonalCredit.studentsCost denied s
    let amount := if later then c.refundAfterFiling else 0
    (Int.ofNat (p.1-amount),p.2-amount)
  (parts.map Prod.fst,(parts.map Prod.snd).sum)

def learningReturnInput (x : Personal.Input) (costs : List Int × Nat) (barred : Bool) : Personal.Input :=
  let b := {x.base with household := {x.base.household with qualifiedTuition := costs.1}}
  {x with base := b,credits := {x.credits with lifeLearningExpenses := costs.2,limitedAOTCRefund := barred}}

structure LearningAccount where
  magi : Int
  expensesByAotcStudent : List Int
  lifetimeExpenses : Nat
  aotcRequested : Nat
  aotcRefund : Nat
  llcRequested : Nat
  taxIncreaseInRefundYear : Nat
  taxes : FamilyClaimAccount
  deriving DecidableEq, Repr, ToJson

def learningAccount (instructions : Bool) (q : CollegeApplication) : Option LearningAccount := do
  guard (collegeApplicationReady q)
  let filing := q.income.base.household.filing
  let barred := studentRefundBar instructions (filing == .mfj) q.support || q.income.child.isSome
  let amounts := collegePools instructions false q
  let x := learningReturnInput q.income amounts barred
  let result ← (Personal.calculate x).toOption
  guard (dependentsOnCollegeReturn q result.events.kin)
  let paid ← q.payments.mapM (fun w => (Payments.reconcile x result w).toOption)
  let account ← personalClaimAccount result paid
  let magi := account.usAGI + result.events.excludedWages
  let gross := D.education2025 filing magi amounts.1 amounts.2 barred
  let after := collegePools instructions true q
  let increase ← if after == amounts then pure 0 else do
    let fixed := {x with base := {x.base with federalItemize := some account.itemizing}}
    let revised ← (Personal.calculate (learningReturnInput fixed after barred)).toOption
    pure (revised.federal.line.netTax-account.federalNetTax).toNat
  return ⟨magi,amounts.1,amounts.2,(gross.aotcNonrefundable+gross.aotcRefundable).toNat,
    gross.aotcRefundable.toNat,gross.llc.toNat,increase,account⟩

def selectedEducation (q : CollegeApplication) : Option LearningAccount := do
  let useInstructions := q.interpretation == .formInstructions
  let chosen ← learningAccount useInstructions q
  if q.interpretation == .requireAgreement then
    let alternate ← learningAccount true q
    guard (chosen.taxes == alternate.taxes && chosen.aotcRefund == alternate.aotcRefund &&
      chosen.taxIncreaseInRefundYear == alternate.taxIncreaseInRefundYear)
  return chosen

def educationFilingRule (k : String) (q : CollegeApplication) : Option (Resolution LearningAccount) := do
  guard (k == "US:25A" || k == "US:25A@GPO2024")
  let r ← selectedEducation q
  return .onlyWhen true r r

theorem educationFiling_exact (k : String) (q : CollegeApplication) (a : LearningAccount) :
    resolve (educationFilingRule k) q = some a ↔ permits (educationFilingRule k) q a :=
  prescribed_effect _ _ _

def collegeExample (id : Dating) : CollegeApplication :=
  let base := Cases.baseline
  let student := (ParentLaw.semester 3 31).student
  let h : Household := {filing := .single,head := ⟨35,false⟩,wages := 55000}
  let elections := {base.elections with headEmploymentSSN := id == .employmentSSNBeforeDue}
  let learner : CourseClaim := ⟨.taxpayer,student,true,some [⟨200,0,0,0,0⟩],0⟩
  {income := {base with base := {base.base with household := h},elections},
   taxpayerID := id,spouseID := none,
   learners := [learner],
   support := ⟨35,true,false,55000,55000⟩,residentFullYearOr6013Election := true,
   incomeIDsAndDisjointCostsVerified := true,payments := some (familyPayments 4200 1000)}

def tuitionPaidBack (id : Dating) : CollegeApplication :=
  let q := collegeExample id
  let s := {(ParentLaw.semester 3 31).student with
    election := .llc,items := [⟨⟨2026,1,15⟩,8000,0,0,true⟩]}
  {q with learners := [⟨.taxpayer,s,false,none,1400⟩]}

def halfSupportStudy (earned : Nat) : CollegeApplication :=
  let q := collegeExample .employmentSSNBeforeDue
  let h := {q.income.base.household with head := ⟨18,false⟩,wages := earned}
  let credits := {q.income.credits with headStudent := true}
  let x := {q.income with base := {q.income.base with household := h},credits}
  {q with income := x,support := ⟨18,true,true,earned,20000⟩}

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem support_one_dollar_either_side :
    (selectedEducation (halfSupportStudy 9999)).map (·.aotcRefund) = some 0 ∧
    selectedEducation (halfSupportStudy 10000) = none ∧
    (learningAccount true (halfSupportStudy 10000)).map (·.aotcRefund) = some 1000 ∧
    (learningAccount false (halfSupportStudy 10000)).map (·.aotcRefund) = some 0 ∧
    (selectedEducation (halfSupportStudy 10001)).map (·.aotcRefund) = some 1000 :=
  by decide +kernel

theorem tuition_refund_recomputes_tax :
    (selectedEducation (tuitionPaidBack .tinByDue)).map
      (fun a => (a.taxes.lifetimeLearning,a.taxIncreaseInRefundYear)) = some (1600,280) ∧
    selectedEducation (tuitionPaidBack .tinAfterDue) = none ∧
    (selectedEducation (collegeExample .tinByDue)).map (·.taxes.americanOpportunity) = some 2500 ∧
    ((collegeExample .tinByDue).learners.all (tuitionIDs true false (collegeExample .tinByDue))) = false :=
  by decide +kernel

end TaxLaw.BusinessCreditsLaw
