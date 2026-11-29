import TaxLaw.EnergyTransfer
namespace TaxLaw.SpecialExcise
open SourceReading Procedure Merchants Lean
inductive PaymentClass where
  | jointOrSurviving | head | other
  deriving Repr,DecidableEq
def fraction4 : PaymentClass → Nat
  | .jointOrSurviving => 4
  | .head => 3
  | .other => 2
inductive Rebate where
  | pandemicFirst | pandemicSecond | arp
  deriving DecidableEq
structure Original where
  firstTaxYearOf : Nat
  group : PaymentClass
  countedAdultsAfterEligibilityIdentityAndExceptions : Nat
  countedDependentsAfterAgeAndIdentity : Nat
  agi : Int
  applicableAdvance : Nat
  eligible : Bool
def pandemicYear (r : Rebate) := if r==.arp then 2021 else 2020
def forRebate (r : Rebate) (x : Original) := x.firstTaxYearOf==pandemicYear r && x.eligible
def residual (r : Rebate) (x : Original) : Nat × Nat :=
  let scale := fraction4 x.group
  let above := x.agi.toNat-37500*scale
  let adult := x.countedAdultsAfterEligibilityIdentityAndExceptions
  let more := x.countedDependentsAfterAgeAndIdentity
  let ahead := x.applicableAdvance
  match r with
  | .arp =>
      let range := 2500*scale
      (1400*(adult+more)*(range-above)-range*ahead,range)
  | .pandemicFirst => (20*(1200*adult+500*more)-above-20*ahead,20)
  | .pandemicSecond => (20*(600*(adult+more))-above-20*ahead,20)
def rebateRule (r : Rebate) := direct (forRebate r) (residual r)
def cares : Article "US:6428" := ⟨rebateRule .pandemicFirst⟩
def caresMore : Article "US:6428A" := ⟨rebateRule .pandemicSecond⟩
def arp : Article "US:6428B" := ⟨rebateRule .arp⟩
theorem no_pandemic_2025 (r : Rebate) (x : Original) (year : x.firstTaxYearOf=2025) :
   forRebate r x = false := by cases r <;> simp [forRebate,pandemicYear,year]
def premiumAssistance : Article "US:6432" :=
  ⟨onFacts (fun q : Nat × Nat × Nat =>
    let (assistancePremiumForegone,overlapForbidden,quarterAvailableTax) := q
    let gain := assistancePremiumForegone-overlapForbidden
    (gain,gain-quarterAvailableTax,"Increase gross income by credit."))⟩
structure Saver where
  starts : Nat
  ageAtClose : Nat
  dependentStudentOrNonresidentWithoutException : Bool
  eligibleNetPayments : Nat
  income : Int
  filing : PaymentClass
  indexedThresholdJoint : Nat
  indexedRangeJoint : Nat
  electSmallCredit : Bool
def qualifying (x : Saver) :=
  x.starts>2026 && x.ageAtClose≥18 && !x.dependentStudentOrNonresidentWithoutException &&
    x.indexedRangeJoint>0
def matchSavings (x : Saver) :=
  let k := fraction4 x.filing
  let percent := 50 - 50*(4*x.income.toNat-x.indexedThresholdJoint*k)/(x.indexedRangeJoint*k)
  let cents := percent * min 2000 x.eligibleNetPayments
  (cents,x.electSmallCredit && cents>0 && cents<10000)
def saverContribution : Article "US:6433" := ⟨direct qualifying matchSavings⟩
structure ElectionChild where
  electionTaxYearBegins : Nat
  childBorn : Nat
  qualifyingCitizen : Bool
  electedAsPrescribedWithPriorValidSSN : Bool
  anyPreviousElection : Bool
def canDeposit (x : ElectionChild) :=
  x.electionTaxYearBegins≥2026 && 2025≤x.childBorn && x.childBorn≤2028 &&
    x.qualifyingCitizen && x.electedAsPrescribedWithPriorValidSSN && !x.anyPreviousElection
def pilotPayment : Article "US:6434" :=
  ⟨direct canDeposit (fun _ => (1000,"To beneficiary account. Protected from listed offsets. Interest no earlier than 2028."))⟩
theorem outside_return_2025 (x : ElectionChild) (s : Saver) :
  canDeposit {x with electionTaxYearBegins:=2025}=false ∧ qualifying {s with starts:=2025}=false := by
  simp [canDeposit,qualifying]
def refundLinks : Article "US:6422" :=
  ⟨Remedy.references ["Chapter 66 B","905(c)","547","7486","Chapter 69","Chapter 70",
    "31 USC 3727","31 USC 3728","Subtitle E","860"]⟩
end TaxLaw.SpecialExcise
