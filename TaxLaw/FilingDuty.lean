import TaxLaw.SourceReading
import TaxLaw.Households

namespace TaxLaw.Returns
open TaxCode.Individual SourceReading Lean

/-! 2025 federal §6012(f). Gross income for §6012 is computed
    before §§121 and 911 exclusions. No netting unrelated losses.
    Compare the literal test with IRS Chart A. Exemption from this
    test alone cannot resolve other grounds for a filing duty. -/
structure IndividualTest where
  beginDate : Nat
  ownGross : Nat
  otherGross : Nat
  married7703 : Bool
  standard63 : Nat
  jointStandard63 : Nat
  jointPermitted : Bool
  homeTogetherAtClose : Bool
  spouseFilesSeparately : Bool
  eitherDependentUnearnedOverMinimum : Bool

def within6012f (s : IndividualTest) := 20171231 < s.beginDate && s.beginDate < 20260101
def excused (s : IndividualTest) :=
  (!s.married7703 && s.ownGross ≤ s.standard63) || (s.jointPermitted &&
    s.ownGross+s.otherGross ≤ s.jointStandard63 && s.homeTogetherAtClose &&
    !s.spouseFilesSeparately && !s.eitherDependentUnearnedOverMinimum)

def incomeDuty (s : IndividualTest) := s.ownGross > 0 && !excused s
theorem separate_ends_exception (s : IndividualTest) (m : s.married7703)
    (files : s.spouseFilesSeparately) : incomeDuty s = true ↔ 0 < s.ownGross := by
  simp [incomeDuty,excused,m,files]

inductive Taxpayer where
  | individual (s : IndividualTest) (exemptUnder871Regulation : Bool)
  | company (taxableA exemptUnder881Regulation : Bool)
  | estate (gross : Nat) (nonresidentAlienBeneficiary : Bool)
  | trust (gross : Nat) (taxableIncome nonresidentAlienBeneficiary : Bool)
  | political527orFund (has527c1 : Bool)
  | homeowners528 (associationTaxableIncome : Bool)
  | bankruptcy7or11 (gross exemptionPlus63c2C : Nat)

def duty : Taxpayer → Option Bool
  | .individual x exempt =>
    if within6012f x then some (!exempt && incomeDuty x) else none
  | .company active waived => some (active && !waived)
  | .estate gross nra => some (gross ≥ 600 || nra)
  | .trust gross inc nra => some (gross ≥ 600 || inc || nra)
  | .political527orFund inc | .homeowners528 inc => some inc
  | .bankruptcy7or11 gross threshold => some (decide (gross ≥ threshold))

inductive Filer where
  | taxpayer | fiduciary | decedentRepresentative | agentGuardianOrCustodian
  | corporationReceiverTrusteeOrAssignee | findAnotherPerson

def acts (t : Taxpayer) (deceased unable partialIndividualReceiver controlsCorporateProperty : Bool) : Filer :=
  match t with
  | .individual .. => if deceased then .decedentRepresentative else if unable then
      (if partialIndividualReceiver then .findAnotherPerson else .agentGuardianOrCustodian)
    else .taxpayer
  | .estate .. | .trust .. | .bankruptcy7or11 .. => .fiduciary
  | .company .. => if controlsCorporateProperty then .corporationReceiverTrusteeOrAssignee else .taxpayer
  | _ => .taxpayer

inductive Reporting where
  | file (x : Taxpayer)
  | person (x : Taxpayer) (deceased unable partialIndividualReceiver allOrSubstantiallyAll : Bool)
  | interest (exemptInterestReceivedOrAccrued : Nat)
  | jointFiduciary (regulationKnowledgeAndStatement : Bool)
  | exemptIRATrustPartnershipShare (underChapter63CD : Bool) (gross taxShare : Int)
  | consolidated

inductive USAnswer where
  | obligation (file : Option Bool) | maker (person : Option Filer)
  | reportExemptInterest (amount : Nat) | oneIsEnough (yes : Bool)
  | gross (n : Int) | chapter6

def instructions : Reporting → USAnswer
  | .file t => .obligation (duty t)
  | .person t a b c d => .maker (if duty t == some true then some (acts t a b c d) else none)
  | .interest n => .reportExemptInterest n
  | .jointFiduciary b => .oneIsEnough b
  | .exemptIRATrustPartnershipShare b gross tax => .gross (if b then tax else gross)
  | .consolidated => .chapter6

def federal : Article "US:6012" := ⟨direct (fun _ => true) instructions⟩

def adultThreshold (f : Filing) (seniors : Nat) (apartYearEnd : Bool) :=
  if f == .mfs || (f == .mfj && apartYearEnd) then 5
  else (B.basicStandard f).toNat + seniors * (if f == .single || f == .hoh then 2000 else 1600)
def chartA (gross limit : Nat) : Bool := gross ≥ limit

theorem exact_disagreement (x : IndividualTest) (single : x.married7703 = false)
    (noJoint : x.jointPermitted = false) :
    incomeDuty x ≠ chartA x.ownGross x.standard63 ↔ x.ownGross = x.standard63 := by
  simp [incomeDuty,excused,chartA,single,noJoint]; grind

-- IRS Table 2, common single or married dependent.
def dependentLimit (married : Bool) (ageAndBlind : Nat) (earned : Nat) :=
  min 15750 (max 1350 (earned+450)) + (if married then 1600 else 2000)*ageAndBlind

def chartB (married separateSpouseItemizes : Bool) (ageAndBlind earned unearned : Nat) :=
  let extra := (if married then 1600 else 2000)*ageAndBlind
  (married && separateSpouseItemizes && earned+unearned ≥ 5) ||
    unearned > 1350+extra || earned > 15750+extra ||
    earned+unearned > dependentLimit married ageAndBlind earned

structure Cutoffs where
  gross : Nat
  agi : Nat
  deriving ToJson, Repr, DecidableEq

-- RTC §18501(d). Base amounts for 2025 are the FTB's published
-- inflation-adjusted numbers. Married/RDP amounts are independently
-- indexed, not twice the single amounts.
def adjustment (seniors dependents : Nat) :=
  let first := if seniors > 0 then 4 else 3
  let one := if dependents ≥ 1 then 47500/first else 0
  let two := if dependents ≥ 2 then 47500/(first+1) else 0
  seniors * 7650 + one + two

def limits (married : Bool) (seniors dependents : Nat) : Cutoffs :=
  let addOn := adjustment seniors dependents
  ⟨(if married then 45887 else 22941)+addOn,(if married then 36711 else 18353)+addOn⟩

theorem two_dependent_limit (c : Bool) (age n : Nat) (more : n ≥ 2) :
    limits c age n = limits c age 2 := by simp [limits,adjustment,more,show n ≥ 1 by omega]

-- Include both spouses/RDPs even if they file separately.
structure StateIncome where
  taxablePart10 : Bool
  couple : Bool
  seniors : Nat
  dependents : Nat
  allGross : Nat
  allAGI : Int
  ownGross : Nat
  standardIfDependent : Option Nat

def overState (s : StateIncome) :=
  let n := limits s.couple s.seniors s.dependents
  s.allGross > n.gross || s.allAGI > (n.agi:Int) || s.standardIfDependent.any (s.ownGross > ·)

def state : Article "CA:18501" := ⟨direct StateIncome.taxablePart10 overState⟩

theorem ca_strict (s : StateIncome) (ordinary : s.standardIfDependent = none) :
    overState s = false ↔
      s.allGross ≤ (limits s.couple s.seniors s.dependents).gross ∧
      s.allAGI ≤ (limits s.couple s.seniors s.dependents).agi := by
  simp [overState,ordinary]

end TaxLaw.Returns
