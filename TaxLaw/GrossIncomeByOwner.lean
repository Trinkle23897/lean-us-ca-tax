import TaxLaw.FederalRateYears
import TaxLaw.StateRatesAndTables
import TaxLaw.MeasuredEarnings
import TaxLaw.ClassroomLimits

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Definitions (Source Receipt61 Instructor Discrimination Action)

def gross61Rows (items : List Receipt61) : List EstimateLine :=
  let total := ParentLaw.grossIncome items
  let cat := fun k =>
    let found := items.filter (fun r => r.category==k && r.incomeEstablished)
    baseLine (total.isSome && !found.isEmpty) (found.map Definitions.included).sum
  [baseLine total.isSome (total.getD 0) ++ cat .other ++
     missingEstimate total.isNone "An exclusion exceeds its receipt.",
   cat .compensation, cat .business, cat .propertyGain, cat .interest,
   cat .rents, cat .royalties, cat .dividends, cat .annuities,
   cat .insuranceEndowment, cat .pensions, cat .discharge, cat .partnership,
   cat .decedent, cat .estateTrust,
   taxLine true "Apply the specified inclusions and exclusions in parts II and III."]

def receiptsAndExclusions : List Receipt61 :=
  [⟨true,.compensation,72000,0⟩,⟨true,.interest,720,700⟩,⟨true,.other,850,0⟩]

theorem income_from_unlisted_source :
    ParentLaw.grossIncome receiptsAndExclusions = some 72870 := by decide +kernel

def eligibleAbove62 (year : Nat) (x : Instructor) :=
  Definitions.eligibleFacility year x.facility && x.hours≥900 &&
    x.job == .teacherInstructorCounselorPrincipalAide

def limit62 (year : Nat) := if year==2025 then 300 else 350

def deductibleClassroom (year : Nat) (x : Instructor) :=
  OrdinaryBase.aboveTeacher x (year==2026)

def deductionLine62 (year : Nat) (x : Definitions.Line) : Nat :=
  match x.basis with
  | .classroom e => min x.allowable (deductibleClassroom year e)
  | _ => Definitions.adjustment x.allowable x.basis

structure EmployeeYear where
  year : Nat
  gross : Int
  head : List Definitions.Line
  joint : Bool := false
  spouse : List Definitions.Line := []
  deductionsAuthorizedAndFeesGroupedByAward : Bool
  deriving Repr, ToJson, FromJson

def civilWeights62 : Discrimination → Nat
  | .civil302 => 62
  | .congressional201to208 => 63
  | .laborRelations => 64
  | .fairLabor => 65
  | .age4or15 => 66
  | .rehabilitation501or504 => 67
  | .erisa510 => 68
  | .titleIX => 69
  | .polygraph => 70
  | .adjustmentRetraining => 71
  | .familyLeave105 => 72
  | .veteransCh43 => 73
  | .revised1977or1979or1980 => 74
  | .civil703or704or717 => 75
  | .housing804to806or808or818 => 76
  | .disability102or202or302or503 => 77
  | .federalWhistleblowerProtection => 78
  | .anyCivilRightsOrEmploymentLawIncludingCommonLaw => 79

def costParagraph : Definitions.Cost → Nat
  | .nonemployeeBusiness _ => 1 | .reimbursement _ => 2 | .performingArts _ => 3
  | .stateLocalOfficial _ => 4 | .classroom _ => 5 | .reserveComponent .. => 8
  | .partVISaleLoss => 9 | .producingRentsOrRoyaltiesPartVI212or611 => 10
  | .lifeTenantTrustBeneficiaryOrEstateSuccessor167or611 => 11 | .employee401c1deduction404 => 12
  | .retirement219 => 13 | .forfeitedTimeDepositProfitLoss165 => 15 | .reforestation194 => 17
  | .repaymentTo501c9or17trustTradingAct231or232 => 18 | .juryCompensationRemittedToEmployer => 19
  | .moving217 => 21 | .archer220 => 22 | .studentLoan221 => 23 | .hsa223 => 25
  | .proceeding p => if Definitions.category21 p.kind then 27 else 26
  | _ => 0

def allOwners62 (q : EmployeeYear) := q.head ++ q.spouse

def oneOwner62 (ls : List Definitions.Line) :=
  (ls.filter (fun x => costParagraph x.basis == 5)).length ≤ 1 &&
  (ls.filter (fun x => costParagraph x.basis == 3)).length ≤ 1

def justified62 (q : EmployeeYear) :=
  q.deductionsAuthorizedAndFeesGroupedByAward && (q.year==2025 || q.year==2026) &&
    (q.joint || q.spouse.isEmpty) && oneOwner62 q.head && oneOwner62 q.spouse &&
    decide ((allOwners62 q).map Definitions.Line.itemKey).Nodup

def netIncome62 (q : EmployeeYear) :=
  q.gross - ((allOwners62 q).map (deductionLine62 q.year)).sum

def actionClause62 : Action → Nat
  | .discrimination p => civilWeights62 p
  | .irs7623b => 28 | .exchange21F => 30 | .stateFalseClaims => 31 | .commodities23 => 32
  | _ => 26

def actionAmount62 (q : EmployeeYear) (left right : Nat) :=
  ((allOwners62 q).map fun l =>
    match l.basis with
    | .proceeding p =>
      if left ≤ actionClause62 p.kind && actionClause62 p.kind ≤ right then deductionLine62 q.year l else 0
    | _ => 0).sum

def teachingBase62 (q : EmployeeYear) (pick : Instructor → Nat) :=
  ((allOwners62 q).map fun l =>
    match l.basis with
    | .classroom e => if eligibleAbove62 q.year e then pick e else 0
    | _ => 0).sum

def categoryRows62 (q : EmployeeYear) : List EstimateLine :=
  let valid := justified62 q
  let money := baseLine valid
  let cost := fun i =>
    let take := (allOwners62 q).filter (fun l => costParagraph l.basis==i)
    baseLine (valid && !take.isEmpty) (take.map (deductionLine62 q.year)).sum
  let suit := fun k => money (actionAmount62 q k k)
  let gone := taxLine true "Repealed."
  [signedLine valid (netIncome62 q) ++ missingEstimate (!valid)
     "Annualize classroom and artist expenses per spouse, group fees by award, and check item identities.",
   cost 1,cost 2,cost 3,cost 4,cost 5,money (teachingBase62 q (·.pedagogicalCurriculumOrStudentDevelopment162)),
   money (teachingBase62 q (·.qualifyingClassroomCost162)),cost 8,cost 9,cost 10,cost 11,cost 12,cost 13,
   gone,cost 15,gone,cost 17,cost 18,cost 19,gone,cost 21,cost 22,cost 23,gone,cost 25,cost 26,cost 27,
   suit 28,money (actionAmount62 q 30 32),suit 30,suit 31,suit 32,cost 27,
   taxUnless valid false "Each cost appears once. Exclude the §199A deduction when computing AGI."]

def testsForEmployees (q : EmployeeYear) : List EstimateLine :=
  let lines := allOwners62 q
  let ok := justified62 q
  let art := fun (test : Definitions.Artist → Bool) =>
    numbers ok (lines.filter fun l => match l.basis with
      | .performingArts a => test a | _ => false).length
  let reimbursed := fun (test : Definitions.Reimbursement → Bool) =>
    numbers ok (lines.filter fun l => match l.basis with
      | .reimbursement a => test a | _ => false).length
  let school := fun (test : Instructor → Bool) =>
    numbers ok (lines.filter fun l => match l.basis with
      | .classroom a => test a | _ => false).length
  let early := fun (test : Nat → Bool → Bool) => school fun e =>
    match e.facility with
    | .earlyChildhood n p => q.year≥2026 && test n p | _ => false
  [art Definitions.performing,art (fun a => (a.artsPayAggregatedByDistinctEmployer.filter (· ≥ 200)).length≥2),
   art (fun a => 10*a.expenses162 > a.grossFromAllArtsEmployment),
   art (fun a => a.jointAGIWithoutThisCategory ≤ 16000),baseLine ok 200,
   art (fun a => !a.married7703a || a.apartAllYear || a.joint6013),art (·.joint6013),
   taxLine (ok && q.joint) "Test expenses and employers of each spouse separately.",
   taxLine (ok && q.joint) "Use combined income for both spouses.",
   taxLine ok "Use §7703(a).",taxLine ok "Use §6013.",
   reimbursed Definitions.accountable,reimbursed (fun a => !(a.requiresSubstantiation || a.regulations274dWaiveForPortion)),
   reimbursed (·.rightToKeepExcess),reimbursed (·.regulations274dWaiveForPortion),
   school (eligibleAbove62 q.year),school (fun a => Definitions.eligibleFacility q.year a.facility),
   early (fun n paid => n>2 && paid),early (fun n _ => n>2),early (fun _ paid => paid),
   school (fun a => match a.facility with | .stateRecognizedK12 => true | _ => false),
   baseLine ok (teachingBase62 q (·.taxFreeOrReimbursed)),baseLine ok (limit62 q.year),
   baseLine ok 250, numbers ok 2014,baseLine ok 50]

def legalCosts62 (q : EmployeeYear) : List EstimateLine :=
  let valid := justified62 q
  let part := fun i => baseLine valid (actionAmount62 q i i)
  [baseLine valid (actionAmount62 q 62 79),
   part 62, part 63, part 64, part 65, part 66, part 67, part 68, part 69,
   part 70, part 71, part 72, part 73, part 74, part 75, part 76, part 77,
   part 78, part 79,
   taxLine (valid && actionAmount62 q 79 79>0) "Civil rights enforcement qualifies.",
   taxLine (valid && actionAmount62 q 79 79>0) "Employment regulation including common-law claims qualifies."]

def computeAGIRows (q : EmployeeYear) :=
  categoryRows62 q ++ testsForEmployees q ++ legalCosts62 q

def preschool62 (children : Nat) : Instructor :=
  ⟨.teacherInstructorCounselorPrincipalAide,.earlyChildhood children true,900,250,200,50,100⟩

def preschoolYear (y : Nat) : EmployeeYear :=
  {year := y,gross := 56000,head := [⟨1,.classroom (preschool62 3),450⟩],
   deductionsAuthorizedAndFeesGroupedByAward := true}

theorem three_children_in_early_education :
    deductibleClassroom 2026 (preschool62 2)=0 ∧
    (netIncome62 (preschoolYear 2025),netIncome62 (preschoolYear 2026))=(56000,55650) ∧
    Definitions.supplementalEducator 2026 (preschool62 3) 350=50 := by decide +kernel

theorem duplicate_employee_costs (q : EmployeeYear) (h : justified62 q) :
    ((allOwners62 q).map Definitions.Line.itemKey).Nodup := by
  simp only [justified62,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.2

theorem income_categories_in_order (q : EmployeeYear) :
    [(categoryRows62 q).length,(testsForEmployees q).length,(legalCosts62 q).length] = [35,26,21] := by rfl

end TaxLaw.IncomeDeductionsLaw
