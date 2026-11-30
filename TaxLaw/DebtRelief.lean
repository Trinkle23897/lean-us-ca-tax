import TaxLaw.StudentDebt

namespace TaxLaw.Cancellation
open SourceReading Lean

structure Mortgage where
  principalBefore : Nat
  acquisitionSecuredBefore : Nat
  home121AndFinancialReason : Bool
  sufficientWrittenArrangementBefore2026 : Bool
  electInsolvencyInstead : Bool
  basisRetainedHome : Nat
  deriving Repr, ToJson, FromJson

def qualified (m : Mortgage) (year : Nat) (ca separate : Bool) (cod : Nat) :=
  let ceiling := if ca then (if separate then 400000 else 800000)
    else (if separate then 375000 else 750000)
  let exempt := min ceiling m.acquisitionSecuredBefore
  -- §17144.5(e) restricts Ch. 152 (2014) to 2013 discharges.
  -- See FTB Mortgage forgiveness debt relief for 2014 and later.
  let timely := if ca then 2007 ≤ year && year < 2014
    else year < 2026 || m.sufficientWrittenArrangementBefore2026
  -- FTB Mortgage forgiveness debt relief. The original 2007–08
  -- provision had half the exclusion cap of the 2009–13 extension.
  let stateLimit := if year < 2009 then (if separate then 125000 else 250000)
                    else if separate then 250000 else 500000
  let statuteLimit := if ca then stateLimit else ceiling
  if timely && m.home121AndFinancialReason && !m.electInsolvencyInstead
  then min statuteLimit (cod - (m.principalBefore - exempt))
  else 0

theorem no_home_in_CA (m : Mortgage) (separate : Bool) (cod : Nat) :
    qualified m 2025 true separate cod = 0 := by simp [qualified]

structure RealBusiness where
  usedInBusinessAndSecured : Bool
  pre1993OrQualifiedAcquisition : Bool
  federalElection : Bool
  outstandingQualified : Nat
  otherSecuredQualified : Nat
  marketValue : Nat
  adjustedDepreciableRealBasisAfterOthers : Nat
  deriving Repr, ToJson, FromJson

def businessLimit (m : RealBusiness) (cCorp : Bool) :=
  if m.usedInBusinessAndSecured && m.pre1993OrQualifiedAcquisition &&
      m.federalElection && !cCorp then
    min (m.outstandingQualified - (m.marketValue-m.otherSecuredQualified))
      m.adjustedDepreciableRealBasisAfterOthers else 0

structure Farm where
  qualifiedPersonDirectFarmDebt : Bool
  lastThreeFarm : Nat
  lastThreeGross : Nat
  afterInsolvency : Attributes
  nextYearQualifiedBasis : Nat
  deriving Repr, ToJson, FromJson

def farmRoom (ca : Bool) (f : Farm) :=
  if f.qualifiedPersonDirectFarmDebt && f.lastThreeGross > 0 &&
      2*f.lastThreeFarm ≥ f.lastThreeGross && f.lastThreeFarm ≤ f.lastThreeGross
  then farmLimit ca f.afterInsolvency f.nextYearQualifiedBasis else 0

inductive Debt
  | ordinary | purchaseMoneySellerReduction
  | residence (loan : Mortgage)
  | student (record : Student)
  | qualifiedBusinessNotFarm (facts : RealBusiness)
  | farming (facts : Farm)
  deriving Repr, ToJson, FromJson

structure Facts where
  year : Nat
  personalObligationOrSubjectProperty : Bool
  title11CourtHasJurisdiction : Bool
  courtGrantedOrPlanApproved : Bool
  liabilitiesImmediatelyBefore : Nat
  assetsImmediatelyBefore : Nat
  cancellation : Nat
  deductibleIfPaid : Nat
  separate : Bool
  cCorporation : Bool
  purpose : Debt
  deriving Repr, ToJson, FromJson

def insolvency (x : Facts) := x.liabilitiesImmediatelyBefore - x.assetsImmediatelyBefore
def court (x : Facts) := x.title11CourtHasJurisdiction && x.courtGrantedOrPlanApproved

def other (ca : Bool) (x : Facts) : Nat :=
  match x.purpose with
  | .student s => if !x.cCorporation && loanException ca x.year s then x.cancellation else 0
  | .purchaseMoneySellerReduction =>
    if !court x && insolvency x == 0 then x.cancellation else 0
  | _ => 0

def potential (ca : Bool) (x : Facts) :=
  x.cancellation - x.deductibleIfPaid - other ca x

def home (ca : Bool) (x : Facts) : Nat :=
  match x.purpose with
  | .residence r => if x.cCorporation then 0 else qualified r x.year ca x.separate (potential ca x)
  | _ => 0

def crop (ca : Bool) (x : Facts) :=
  match x.purpose with
  | .farming r => farmRoom ca r
  | _ => 0

def real (x : Facts) :=
  match x.purpose with
  | .qualifiedBusinessNotFarm b => businessLimit b x.cCorporation
  | _ => 0

structure Outcome where
  notSection108a : Nat
  bankruptcy : Nat
  qualifiedHome : Nat
  insolvent : Nat
  farm : Nat
  businessReal : Nat
  taxable : Nat
  deriving Repr, ToJson, DecidableEq

def Outcome.reducing (r : Outcome) := r.bankruptcy + r.insolvent + r.farm

def underCourt (ca : Bool) (x : Facts) : Outcome :=
  let p := potential ca x
  ⟨x.cancellation-p,p,0,0,0,0,0⟩

def ordinary (ca : Bool) (x : Facts) : Outcome :=
  let p := potential ca x
  let h := min p (home ca x)
  let i := min (p-h) (insolvency x)
  let f := min (p-h-i) (crop ca x)
  let r := min (p-h-i-f) (real x)
  ⟨x.cancellation-p,0,h,i,f,r,p-h-i-f-r⟩

def determine (ca : Bool) (x : Facts) := if court x then underCourt ca x else ordinary ca x

def rule (ca corporateOnly : Bool) :=
  checked (fun x => x.personalObligationOrSubjectProperty && x.year == 2025 &&
     (!ca || x.cCorporation == corporateOnly)) court (ordinary ca) (underCourt ca)
      (determine ca) (fun _ _ => rfl)

def usCancellation : Article "US:108" := ⟨rule false false⟩
def stateCancellation : Article "CA:17144" := ⟨rule true false⟩
def companyCancellation : Article "CA:24307" := ⟨rule true true⟩
def homeCancellation : Article "CA:17144.5" :=
  ⟨direct (fun x : Facts => !court x && x.personalObligationOrSubjectProperty && !x.cCorporation)
    (home true)⟩

theorem all_dollars (ca : Bool) (x : Facts) :
    let r := determine ca x
    r.notSection108a + r.reducing + r.qualifiedHome + r.businessReal + r.taxable = x.cancellation ∧
    r.insolvent ≤ insolvency x := by
  unfold determine
  split <;> simp only [Outcome.reducing,underCourt,ordinary,potential] <;> omega

theorem title11_priority (ca : Bool) (x : Facts) (h : court x = true) :
    let r := determine ca x
    r.insolvent+r.farm+r.qualifiedHome+r.businessReal+r.taxable = 0 ∧
    r.bankruptcy = potential ca x := by simp [determine,h,underCourt]

theorem ordered_loan :
    let m := Mortgage.mk 735000 625000 true false false 0
    qualified m 2025 false false 115000 = 5000 ∧
    qualified m 2025 false false 110000 = 0 ∧
    qualified {m with electInsolvencyInstead := true} 2025 false false 115000 = 0 := by decide +kernel

theorem real_election (m : RealBusiness) (h : m.federalElection = false) :
    businessLimit m false = 0 ∧ businessLimit m true = 0 := by simp [businessLimit,h]

end TaxLaw.Cancellation
