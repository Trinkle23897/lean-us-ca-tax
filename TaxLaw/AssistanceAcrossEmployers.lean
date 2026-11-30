import TaxLaw.StudyPlans
import TaxLaw.TransitAndTransfer
import TaxLaw.FederalRateYears

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ExclusionLaw (Affiliation Course SchoolIndex StudyCost EducationProgram)

structure SchoolPayment where
  topic : Course
  amount : Nat
  directProvision : Bool
  deriving Repr, ToJson, FromJson

structure SchoolAidYear where
  index : SchoolIndex
  payments : List SchoolPayment
  program : EducationProgram
  role : Affiliation
  incorporated : Bool
  previousExclusionsThisYear : Nat
  deriving Repr, ToJson, FromJson

def schoolPaid (x : SchoolAidYear) (p : SchoolPayment → Bool) :=
  ((x.payments.filter p).map SchoolPayment.amount).sum

def aidSubtotal (ca : Bool) (x : SchoolAidYear) :=
  schoolPaid x fun p => ExclusionLaw.eligibleCourse ca p.topic == some true

def remainingAssistance (ca : Bool) (x : SchoolAidYear) : Option Nat := do
  let (employee,omitted,_) ← ExclusionLaw.participants ca x.role
  if !employee || omitted || !ExclusionLaw.qualifiedPlan x.program then return 0
  let limit ← ExclusionLaw.schoolCeiling ca x.index
  guard (x.payments.all (fun p => p.topic.start.valid) && x.previousExclusionsThisYear ≤ limit)
  return min (limit - x.previousExclusionsThisYear) (aidSubtotal ca x)

def degreeReimbursement (ca : Bool) (x : SchoolAidYear) : List EstimateLine :=
  let facts := ExclusionLaw.participants ca x.role
  let p := x.program.ingredients
  let role := x.role
  let employee := facts.any (·.1)
  let total := remainingAssistance ca x
  let cap := ExclusionLaw.schoolCeiling ca x.index
  let claim := baseLine total.isSome (total.getD 0) ++
    missingEstimate total.isNone "Verify adjustment, ownership, earlier exclusions and course dates"
  let ceiling := baseLine cap.isSome (cap.getD 0)
  let t := fun (yes : Bool) => taxLine yes
  let eligible := fun (s : SchoolPayment) => ExclusionLaw.eligibleCourse ca s.topic == some true
  let subtotal := baseLine total.isSome (aidSubtotal ca x)
  let defn := t employee "Education assistance rules"
  let amount := fun test => baseLine total.isSome (schoolPaid x test)
  let ineligible := fun kind => amount (fun s => s.topic.kind == kind)
  let owner := baseLine (20*p.ownerAndFamilyExpense ≤ p.employerExpense) p.ownerAndFamilyExpense
  let writing := t (Fringe.openPlan p) "Separate written plan satisfying all tests"
  let group := t p.eligibleClassNondiscriminatory "Nondiscriminatory class" ++
    t (facts.any (·.2.1)) "Omit eligible collective bargaining unit for discrimination test"
  let choice := taxUnless p.separateWrittenEmployeePlan p.cashChoice "No cash choice"
  let fund := t (!x.program.funded) "Funding optional"
  let notice := t p.notified "Employees received reasonable notification"
  let self := t (role.soleProprietor || role.partnerClassed401c1) "Include self-employed section 401(c)(1) worker"
  let sole := t role.soleProprietor "Treat sole proprietor as own employer"
  let partner := t role.partnerClassed401c1 "Partnership treated as employer"
  let standards := t employee "Other permissible terms"
  let useOK := t x.program.differentUtilization "Different utilization permitted"
  let grade := t x.program.graduationOrGradeRequired "Grade or successful completion condition permitted"
  let preserve := t employee "Independent deduction or inclusion rules for other amounts remain available"
  let same := claim ++ t (total.getD 0 > 0) "No deduction or credit for the excluded amount"
  let post := !ca && x.index.startYear>2026
  if ca then
    [claim ++ ceiling,defn,subtotal,ineligible .retainedToolsOrSupplies,ineligible .mealsLodgingTravel,
      ineligible .sportGameOrHobby,
      amount (fun s => s.topic.graduateAdvancedDegreeKind && s.topic.start.stamp>19960630 && s.topic.start.year<2000),
      writing,group,owner,choice,fund,notice,self,defn,sole,partner,standards,useOK,grade,preserve,same,
      t employee "Separate California provision replaces section 127",
      amount (fun s => s.topic.start.valid && s.topic.start.stamp>19960630)]
  else
    [claim,ceiling,writing,group,owner,choice,fund,notice,defn,subtotal,
     amount (fun s => eligible s && !s.directProvision && s.topic.kind != .ownLoan221PrincipalOrInterest),
     amount (fun s => eligible s && s.topic.kind == .ownLoan221PrincipalOrInterest),
     amount (fun s => eligible s && s.directProvision && s.topic.kind != .ownLoan221PrincipalOrInterest),
     amount (fun s => [.retainedToolsOrSupplies,.mealsLodgingTravel,.sportGameOrHobby].contains s.topic.kind),
     self,sole ++ partner,t x.incorporated "Use 1563(d),(e) except (e)(3)(C)",
     t (!x.incorporated) "Use analogous attribution",standards,useOK,grade,preserve,same,
     t post "Index annual cap",baseLine post 5250,
     [clause (post && cap.isSome) False (.rate x.index.adjustment x.index.denominator)],
     baseLine (post && cap.isSome) (cap.getD 0-5250), t employee "See section 6039D reporting"]

def loanAndCourse (year used : Nat) : SchoolAidYear :=
  ⟨⟨year,3,100⟩,[⟨ExclusionLaw.masters year,1900,false⟩,
      ⟨⟨.ownLoan221PrincipalOrInterest,⟨year,6,10⟩,false,true⟩,4000,false⟩],
    ⟨(ExclusionLaw.training 5000).us,false,true,true⟩,ExclusionLaw.trainedStaff 500,false,used⟩

theorem owner_and_first_employer :
    remainingAssistance false (loanAndCourse 2025 4000) = some 1250 ∧
    remainingAssistance false (loanAndCourse 2027 0) = some 5400 ∧
    remainingAssistance true (loanAndCourse 2027 0) = some 1900 ∧
    remainingAssistance false {(loanAndCourse 2025 0) with
      program := ⟨(ExclusionLaw.training 5001).us,false,true,true⟩} = some 0 := by decide +kernel

structure AcademicBenefits where
  aid : Definitions.Scholarship
  discount : Definitions.Tuition
  directlyEmployed : Bool
  deriving Repr, ToJson, FromJson

def scholarshipRows (q : AcademicBenefits) : List EstimateLine :=
  let a := q.aid
  let d := q.discount
  let allowed := a.degreeAtSchool170
  let award := Definitions.excluded a
  let tuition := Definitions.reduced d
  let grant := baseLine allowed
  let bar := Definitions.serviceBar a.requiredService a.program
  let barTuition := Definitions.serviceBar d.servicePayment d.program
  let exception := fun p => taxLine
    ((a.requiredService && a.program == p) || (d.servicePayment && d.program == p)) "Exception for required services"
  [grant award,taxLine allowed "Degree candidate at qualifying organization",grant award,
   grant (a.attendanceCosts+a.booksSuppliesEquipmentOrCourseFees),grant a.attendanceCosts,
   grant a.booksSuppliesEquipmentOrCourseFees,baseLine bar a.grant ++ baseLine barTuition d.value,
   taxLine ((a.requiredService && !bar) || (d.servicePayment && !barTuition)) "Service exception applies",
   exception .healthCorps,exception .armedForcesHealth,exception .workCollege,
   baseLine true tuition,baseLine (d.employeeOfAndEducationAtCoveredOrganizations && d.forSelfOr132h) tuition,
   baseLine (d.forSelfOr132h && q.directlyEmployed) tuition,
   baseLine (d.forSelfOr132h && !q.directlyEmployed) tuition,
   taxUnless d.highlyCompensated414q d.substantiallySameTermsReasonableNondiscriminatoryGroup
     "Deny discriminatory reduction",taxLine true "Paragraph (4) repealed",
   taxLine (d.graduate && d.graduateTeachingOrResearchAtThatSchool) "Graduate teaching or research exception"]

def partyTransfer (d : Listed.Donation) : List EstimateLine :=
  let ok := (ReceiptsLaw.transfer84 d).isSome
  let sold := ok && d.to527e1 && d.value>d.basis
  [taxLine sold "Deemed disposition",taxLine d.to527e1 "Political donee",
   baseLine (d.value>d.basis) (d.value-d.basis),quarterDate sold d.transferDay ++ baseLine sold d.value ++
     missingEstimate (!ok) "Review recognized gain and transfer date",
   baseLine sold (d.basis+d.recognized),taxLine d.to527e1 "Section 527(e)(1) organization"]

def rideTag : Fringe.Ride → Nat
  | .dailyPool _ seats => if seats < 7 then 6 else if seats < 16 then 2 else 19
  | .privateBus .. => 20 | .publicTransit .. => 4 | .taxiSubscription => 5
  | .rideshareParking => 7 | .bicycle => 8 | .ferry => 9 | .alternativeReducedSolo => 10
  | .telecommuteCenter => 11 | .other => 17

structure BusBenefit where
  commute : ReceiptsLaw.Commuter
  acquiredAfterEnactment : Bool
  electedPlacedInServiceYear : Bool
  deriving Repr, ToJson, FromJson

def tripBenefit (q : BusBenefit) : ReceiptsLaw.Commuter :=
  let c := q.commute
  let b := c.benefit
  match b.arrangement with
  | .privateBus s m n _ => {c with benefit := {b with
      arrangement := .privateBus s m n (q.acquiredAfterEnactment && q.electedPlacedInServiceYear)}}
  | _ => c

def commuteRows (q : BusBenefit) : List EstimateLine :=
  let c := tripBenefit q
  let r := c.benefit.arrangement
  let tag := rideTag r
  let n := ReceiptsLaw.exemptRide c
  let valid := c.benefit.employerForEmployeeInCAExcludingSalary
  let item := fun k => baseLine (valid && tag == k) n
  let bus := match r with | .privateBus s m total _ => (s,m,total) | _ => (0,0,0)
  let car := tag == 20
  let listed := taxLine valid "Participating in California ridesharing"
  [baseLine valid n,listed,item 2,item 19 ++ item 20,item 4,item 5,item 6,item 7,item 8,item 9,item 10,item 11,
   listed,item 2,item 4,item 4,item 5,item 17,item 6,item 19,item 20,
   numbers (car && bus.1≥7) bus.1,
   [clause (car && bus.2.2>0 && 2*bus.2.1≥bus.2.2 && bus.2.1≤bus.2.2) False (.rate bus.2.1 bus.2.2)],
   taxLine (car && q.acquiredAfterEnactment) "Acquisition within stated period",
   taxLine (car && q.electedPlacedInServiceYear) "Taxpayer elected treatment",item 7,item 10]

def groupCommute (miles : Nat) : BusBenefit :=
  ⟨⟨⟨true,.privateBus 7 miles 500 true,700⟩,false⟩,true,true⟩

theorem bus_half_mileage :
    ReceiptsLaw.exemptRide (tripBenefit (groupCommute 249)) = 0 ∧
    ReceiptsLaw.exemptRide (tripBenefit (groupCommute 250)) = 700 ∧
    ReceiptsLaw.exemptRide (tripBenefit {(groupCommute 250) with electedPlacedInServiceYear := false}) = 0 :=
  by decide +kernel

end TaxLaw.IncomeDeductionsLaw
