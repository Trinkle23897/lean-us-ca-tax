import TaxLaw.ResearchPoolCharges

namespace TaxLaw.BusinessCreditsLaw
open Lean
open ExpenseLaw (ClaimType Location BasicPayment basicEligible basic41 ResearchSplit)
open California (Date)

inductive CollegePayee where
  | university3304 (qualifies170 : Bool)
  | scientificResearch501c3
  | universityResearchPromoter (section501c6 : Bool) (substantiallyAllFunds : Bool)
      (substantiallyAllBasicPayments : Bool)
  | grantsOnly (establishedAndMaintainedBy : Date) (validFoundationElection : Bool)
  | californiaException
  | unrelatedType
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Determine entity classification, purpose and tax exemption as facts.
    For C and D, verify the written agreements with qualifying universities.
    D includes grant makers maintained by qualifying nonprofit sponsors. -/
structure CollegePayment where
  payee : CollegePayee
  exemptNonFoundation501a : Bool
  writtenCash : Bool
  payeePerforms : Bool
  location : Location
  originalScientificNoncommercial : Bool
  basicOrApplied : Bool
  styleOrExploration : Bool
  artsSocialHumanities : Bool
  paid : Nat
  /-- Verified share of the aggregate basic payment included in the
      contract pool, needed when different contract rates apply. -/
  assignedToBase : Nat
  provider : LabProvider
  deriving Repr, ToJson, FromJson

def qualifiedCollege (p : CollegePayment) :=
  match p.payee with
  | .university3304 ok => ok
  | .scientificResearch501c3 => p.exemptNonFoundation501a
  | .universityResearchPromoter _ funds basic => p.exemptNonFoundation501a && (funds || basic)
  | .grantsOnly established elected =>
      p.exemptNonFoundation501a && established.valid && established.stamp < 19810710 && elected
  | _ => false

def sponsoredGrants : CollegePayee → Bool
  | .universityResearchPromoter .. | .grantsOnly .. => true
  | _ => false

def asCollegePayment (corporate : Bool) (p : CollegePayment) : BasicPayment :=
  ⟨corporate,p.writtenCash,p.payeePerforms || sponsoredGrants p.payee,qualifiedCollege p,
   p.payee == .californiaException,
   p.originalScientificNoncommercial && (p.location == .california || p.location == .otherUnitedStates),
   p.basicOrApplied && p.location == .california,p.styleOrExploration,p.artsSocialHumanities,
   p.paid,p.assignedToBase,0⟩

def contractPercent (state : Bool) (p : LabProvider) :=
  if !state && approvedEnergy p then 100 else if nonprofitLab p then 75 else 65

inductive ScientificFirm where
  | regularCorporation | sCorporation | personalHolding | service | other
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Period ending before the first tax year beginning after 1983.
    Base amounts reflect any short-period and apportionment rules. The
    index factor is the applicable §1(f)(3) adjustment, supplied as a
    ratio. Nondesignated donations are amounts outside both prior pools. -/
structure BasicStudy where
  firm : ScientificFirm := .regularCorporation
  payments : List CollegePayment := []
  fullYearInBase : Bool := false
  baseEnds : Nat := 1983
  averageInHouse : Nat := 0
  averageContract : Nat := 0
  treatedAsContractInBase : Nat := 0
  averageNondesignated : Nat := 0
  indexNumerator : Nat := 0
  indexDenominator : Nat := 1
  currentNondesignated : Nat := 0
  allocationsAndBasisCertified : Bool := false
  deriving Repr, ToJson, FromJson

def adjustmentAnchor (b : BasicStudy) :=
  if b.baseEnds == 1983 || b.baseEnds == 1984 then 1987 else b.baseEnds

def basicSplit (state : Bool) (b : BasicStudy) (p : CollegePayment) : ResearchSplit :=
  basic41 (if state then .caCorp else .federal) (asCollegePayment (b.firm == .regularCorporation) p)

def eligibleBasics (state : Bool) (b : BasicStudy) :=
  b.payments.filter (fun p => basicEligible (if state then .caCorp else .federal)
    (asCollegePayment (b.firm == .regularCorporation) p))

def basicSpending (state : Bool) (b : BasicStudy) :=
  ((eligibleBasics state b).map CollegePayment.paid).sum

def minimumBasicStudy (state : Bool) (b : BasicStudy) :=
  let ordinary := max (DRD.ratio 1 100 (b.averageInHouse+b.averageContract)) b.treatedAsContractInBase
  if b.fullYearInBase then ordinary else max ordinary (DRD.ratio 1 2 (basicSpending state b))
def adjustedGiving (b : BasicStudy) :=
  DRD.ratio b.indexNumerator b.indexDenominator b.averageNondesignated
def effortAmount (b : BasicStudy) := adjustedGiving b - b.currentNondesignated
def totalBasicBase (state : Bool) (b : BasicStudy) := minimumBasicStudy state b + effortAmount b
def allocatedContract (state : Bool) (b : BasicStudy) :=
  (b.payments.map (fun p => (basicSplit state b p).contractPortion)).sum
def basicQRECents (state : Bool) (b : BasicStudy) :=
  (b.payments.map (fun p => (basicSplit state b p).contractPortion * contractPercent state p.provider)).sum

def annualBasicKnown (state : Bool) (b : BasicStudy) :=
  b.payments.isEmpty ||
  (b.allocationsAndBasisCertified && b.indexDenominator > 0 &&
    b.payments.all (fun p => (basicSplit state b p).contractPortion == p.assignedToBase) &&
    allocatedContract state b == min (totalBasicBase state b) (basicSpending state b))

def outsideQRE (state : Bool) (b : BasicStudy) :=
  basicSpending state b - totalBasicBase state b

theorem qualified_grants_split (state : Bool) (b : BasicStudy)
    (h : annualBasicKnown state b = true) :
    allocatedContract state b + outsideQRE state b = basicSpending state b := by
  by_cases hempty : b.payments = []
  · simp [allocatedContract,outsideQRE,basicSpending,eligibleBasics,hempty]
  · simp [annualBasicKnown,hempty] at h
    simp only [outsideQRE]
    omega

def collegeLab (assigned : Nat) : CollegePayment :=
  ⟨.university3304 true,true,true,true,.california,true,true,false,false,10000,assigned,
    {higherEducation3304 := true,energyResearch := true}⟩

def collegeStudy (assigned : Nat) : BasicStudy :=
  {payments := [collegeLab assigned], allocationsAndBasisCertified := true}

theorem basic_new_firm_and_energy :
    annualBasicKnown false (collegeStudy 4999) = false ∧
    annualBasicKnown false (collegeStudy 5000) = true ∧
    basicQRECents false (collegeStudy 5000) = 500000 ∧
    basicQRECents true (collegeStudy 5000) = 325000 ∧
    outsideQRE true (collegeStudy 5000) = 5000 := by decide +kernel

end TaxLaw.BusinessCreditsLaw
