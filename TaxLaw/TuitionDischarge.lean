import TaxLaw.LoanOrigins
namespace TaxLaw.ExclusionLaw
open Lean
open Cancellation
inductive Condition where | HEA437orParallel | HEA464c1F | death | totalPermanent | other
 deriving DecidableEq, Repr, ToJson, FromJson
inductive HealthService where | PHS338Bg | state338I | designatedStateHealthShortage | other
 deriving DecidableEq, Repr, ToJson, FromJson

structure TuitionFacts where
 year : Nat
 loan : CollegeDebt
 serviceForDisqualifyingOrganizationF3 : Bool := false
 serviceForDisqualifyingOrganizationARPA : Bool := false
 pursuantToSpecifiedPeriodOccupationAndBroadEmployers : Bool := false
 health : HealthService := .other
 ground : Condition := .other
 qualifyingSSNProvided : Bool := false
 repayment : Repayment := .other
 campus : Bool := false
 forCSU : Bool := false
 deriving Repr, FromJson, ToJson

def recordLoan (f : TuitionFacts) : Student :=
 { lender:=rescueLoan f.loan
   qualified108f2:=student108 f.loan
   disallowedForServicesToSchoolOrPrivateLender:=f.serviceForDisqualifyingOrganizationARPA
   disallowedService108f3:=f.serviceForDisqualifyingOrganizationF3
   byContractSpecifiedTimeProfessionBroadEmployers:=f.pursuantToSpecifiedPeriodOccupationAndBroadEmployers
   qualifiedHealthProgram:=f.health != .other
   educationSecretary:=f.repayment
   stateUniversityForgivable:=f.campus
   qualifyingDeathOrTotalPermanentDisability:=
       (student108 f.loan || f.loan.privateEducationLoan140) && f.ground != .other
   validEmploymentSSNOnReturn:=f.qualifyingSSNProvided }

def Labor (f : TuitionFacts) : Prop :=
 ForService f.loan ∧ f.pursuantToSpecifiedPeriodOccupationAndBroadEmployers ∧
   ¬f.serviceForDisqualifyingOrganizationF3
def employment (f : TuitionFacts) :=
 (qualifyingService false (recordLoan f), (recordLoan f).qualifiedHealthProgram)
theorem two_grounds (f : TuitionFacts) (v : Bool × Bool) :
 some (employment f)=some v ↔ (v.1=true ↔ Labor f) ∧
 (v.2=true ↔ f.health=.PHS338Bg ∨ f.health=.state338I ∨ f.health=.designatedStateHealthShortage) := by
 have q := (service_loan f.loan _).mp rfl
 cases v; cases h : f.health <;> simp [Labor,employment,recordLoan,qualifyingService,h,← q] <;> grind
def campusService (f : TuitionFacts) := (f.campus,f.campus && f.forCSU)
theorem university (f : TuitionFacts) (v : Bool × Bool) :
 some (campusService f)=some v ↔ (v.1=true ↔ f.campus) ∧ (v.2=true ↔ f.campus ∧ f.forCSU) := by
 cases v; simp [campusService]; grind
def educationPlan (f : TuitionFacts) := separateCA f.year f.repayment
theorem canceled_or_repaid (f : TuitionFacts) (v : Bool) :
 some (educationPlan f)=some v ↔ (v=true ↔
   (f.repayment=.incomeBased1098e ∧ 2014≤f.year) ∨
   (f.repayment=.incomeContingent1087ee ∧ 2017≤f.year ∧ f.year≤2021)) := by
 cases h : f.repayment <;> simp [educationPlan,separateCA,h] <;> grind

def EarlyRescue (f : TuitionFacts) : Prop :=
 2021≤f.year ∧ f.year<2026 ∧ Rescue f.loan ∧ f.serviceForDisqualifyingOrganizationARPA=false
def specialDischarge (f : TuitionFacts) := specialARPA f.year (recordLoan f)
theorem special_discharge (f : TuitionFacts) (v : Bool) :
 some (specialDischarge f)=some v ↔ (v=true ↔ EarlyRescue f) := by
 have l := (relief_loan f.loan _).mp rfl
 have pay := loan_real f.loan
 simp [specialDischarge,specialARPA,recordLoan,EarlyRescue,← l,coveredRescue]; grind

def Hardship (ca : Bool) (f : TuitionFacts) : Prop :=
  (ForService f.loan ∨ f.loan.privateEducationLoan140 ∨ ca ∧ f.campus) ∧
  f.ground∈[.HEA437orParallel,.HEA464c1F,.death,.totalPermanent]
def periodException (ca : Bool) (f : TuitionFacts) : Option Bool :=
 if !ca && f.year<2026 then none else
 let s := recordLoan f
 let k := s.qualifyingDeathOrTotalPermanentDisability || (ca && f.campus && f.ground != .other)
 some (schoolWindow ca f.year {s with qualifyingDeathOrTotalPermanentDisability:=k})
theorem current_discharge (ca : Bool) (f : TuitionFacts) (v : Bool) :
 periodException ca f=some v ↔ (ca ∨ f.year≥2026) ∧ (v=true ↔
 (ca ∧ EarlyRescue f) ∨
 (Hardship ca f ∧ ((ca ∧ 2019≤f.year ∧ f.year≤2020) ∨
     (f.year≥2026 ∧ (ca ∨ f.qualifyingSSNProvided))))) := by
 have k := (service_loan f.loan _).mp rfl
 have j := (special_discharge f _).mp rfl
 have e (u : Bool) : u=v ↔ (v=true ↔ u=true) := by cases u <;> cases v <;> simp
 have grounds : f.ground ∈ [Condition.HEA437orParallel,.HEA464c1F,.death,.totalPermanent] ↔
                f.ground ≠ Condition.other := by cases f.ground <;> simp
 cases ca <;> simp [periodException,schoolWindow,Hardship,← k,← j,specialDischarge,
               specialARPA,recordLoan,grounds,e] <;> grind

def debtReport (x : ReportFacts) : Option Bool :=
 if x.filed.valid then some (x.filed.stamp≤20261001 &&
    x.laOfficeToLegislature9795 && x.estimatesExcludedFilersAndDollarsToExtentAvailable) else none
theorem debt_relief_indicators (x : ReportFacts) (v : Bool) :
 debtReport x=some v ↔ x.filed.valid ∧ (v=true ↔ x.filed.stamp≤20261001 ∧
    x.laOfficeToLegislature9795 ∧ x.estimatesExcludedFilersAndDollarsToExtentAvailable) := by
 simp [debtReport]; grind

def privateRelief (y : Nat) : TuitionFacts :=
 {year:=y,loan:={maker:=.other,privateEducationLoan140:=true},ground:=.totalPermanent}
def stateRelief (y : Nat) : TuitionFacts :=
 {year:=y,loan:={maker:=.usInstrument},repayment:=.incomeContingent1087ee}
def serves : TuitionFacts :=
 {year:=2025,loan:=refinanceExample,pursuantToSpecifiedPeriodOccupationAndBroadEmployers:=true}
def campusServiceLoan : TuitionFacts :=
 {year:=2025,loan:={maker:=.school170},campus:=true,forCSU:=true}
end TaxLaw.ExclusionLaw
