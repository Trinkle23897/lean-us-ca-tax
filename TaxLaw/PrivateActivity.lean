import TaxLaw.MinimumBusiness

namespace TaxLaw.Alt
open Lean SourceReading
open California (Date)

structure PrivateUse where
  /-- §141 proceeds and payments in whole dollars, after the
      special rules for public use, proceeds and aggregation. -/
  proceeds : Nat
  privateUse : Nat
  paymentOrSecurity : Nat
  unrelatedPrivate : Nat
  relatedPrivateAndGovernment : List (Nat × Nat)
  disproportionateSecurity : Nat
  outputExcludingWater : Nat
  priorIssueNonqualifiedSameProject : Nat
  allocatedExcessVolumeCap : Nat
  privateLoansNotExcepted : Nat
  purchasesOfNonGovernmentOutputNotExcepted : Nat
  deriving FromJson, ToJson, Repr

def nonqualified (p : PrivateUse) := min p.privateUse p.paymentOrSecurity

def disparate (p : PrivateUse) := p.unrelatedPrivate +
  (p.relatedPrivateAndGovernment.map (fun a => a.1-a.2)).sum

def loanOrOutput (n gross : Nat) := 20*n > gross || n > 5000000

def businessOrLoan (p : PrivateUse) :=
  10*nonqualified p > p.proceeds ||
    (20*min (disparate p) p.disproportionateSecurity > p.proceeds) ||
    (20*p.outputExcludingWater ≥ p.proceeds &&
      nonqualified p > 15000000-p.priorIssueNonqualifiedSameProject) ||
    nonqualified p > p.allocatedExcessVolumeCap+15000000 ||
    loanOrOutput p.privateLoansNotExcepted p.proceeds

def outputAcquisition (p : PrivateUse) := loanOrOutput p.purchasesOfNonGovernmentOutputNotExcepted p.proceeds
def isPrivate (p : PrivateUse) := businessOrLoan p || outputAcquisition p
def specialOutput (p : PrivateUse) := outputAcquisition p && !businessOrLoan p

def augustTest (p : PrivateUse) :=
  4*nonqualified p > p.proceeds || 20*p.privateLoansNotExcepted > p.proceeds || outputAcquisition p

inductive Purpose where
  | unqualified | exemptFacility (netForQualifiedRentalProjectsBps : Nat)
  | mortgage | veteranMortgage | smallIssue | studentLoan | redevelopment | charity501c3
  deriving DecidableEq, Repr, FromJson, ToJson

def housing : Purpose → Bool
  | .mortgage | .veteranMortgage => true
  | .exemptFacility b => b ≥ 9500
  | _ => false

structure Bond where
  stateLocalDebt : Bool
  uses : PrivateUse
  purpose : Purpose
  meets146and147WhichApply : Bool
  arbitrage : Bool
  meets149 : Bool
  current : Date
  /-- Earliest original and immediately preceding issuance,
      respectively. The other two original-treatment facts
      reflect THAT issue, irrespective of subsequent changes. -/
  original : Option Date
  refunded : Option Date
  augustTestOnOriginal : Bool
  originalHousingException : Bool
  caOrLocalCA : Bool
  strips : Bool
  interest : Nat
  minimumOnlyDeduction : Nat
  deriving Repr, ToJson, FromJson

def privateQualified (b : Bond) := isPrivate b.uses && b.purpose != .unqualified && b.meets146and147WhichApply

def bars103 (b : Bond) := (isPrivate b.uses && !privateQualified b) || b.arbitrage || !b.meets149
def exempt103 (b : Bond) := b.stateLocalDebt && !bars103 b

def privateBond : Article "US:141" := ⟨direct (fun b : Bond => b.uses.proceeds > 0)
  (fun b => (isPrivate b.uses,privateQualified b,specialOutput b.uses))⟩
def governmentDebt : Article "US:103" :=
  ⟨checked Bond.stateLocalDebt bars103 Bond.interest (fun _ => 0)
     (fun b => if exempt103 b then b.interest else 0)
     (by intro b ok; simp [exempt103,ok]; split <;> simp_all)⟩

theorem both_private_tests (x : PrivateUse) :
    10*nonqualified x > x.proceeds ↔
      10*x.privateUse > x.proceeds ∧ 10*x.paymentOrSecurity > x.proceeds := by
  unfold nonqualified; omega

theorem volume_cap_alone_insufficient (x : Bond) (bad : x.arbitrage) :
    exempt103 {x with meets146and147WhichApply := true} = false := by
  simp [exempt103,bars103,bad]

def beforeReform (d : Date) (higherTest : Bool) :=
  d.stamp < 19860808 || (d.stamp < 19860901 && !higherTest)

/-- Under (vi)(III), refunding a 2004–08 issue tests the date
    of the refunding instead of looking back to the original. -/
def recoveryDate (x : Bond) := if x.refunded.any (fun d => 2004 ≤ d.year && d.year ≤ 2008)
  then x.current else x.original.getD x.current

def exception57 (x : Bond) :=
  beforeReform x.current (augustTest x.uses) ||
    x.original.any (fun d => beforeReform d x.augustTestOnOriginal) ||
    x.purpose == .charity501c3 ||
    (housing x.purpose && x.current.stamp > 20080730 &&
      (x.original.isNone || x.originalHousingException)) ||
    (recoveryDate x).year == 2009 || (recoveryDate x).year == 2010

def preference57 (x : Bond) :=
  if exempt103 x && isPrivate x.uses && !exception57 x then x.interest - x.minimumOnlyDeduction else 0

def caDebt : Article "CA:17133" :=
  ⟨checked Bond.caOrLocalCA Bond.strips (fun b => some b.interest)
     (fun _ => none) (fun b => if b.strips then none else some b.interest) (fun _ _ => rfl)⟩

def selectExample (fullInterest : Bool) : PrivateUse :=
  ⟨10000000,5000000,if fullInterest then 1000001 else 1000000,0,[],0,0,0,0,0,0⟩

def airport (y : Nat) (ca : Bool) : Bond :=
  ⟨true,selectExample true,.exemptFacility 0,true,false,true,⟨y,3,17⟩,none,none,
    false,false,ca,false,130000,0⟩

theorem period_exception :
    isPrivate (selectExample false) = false ∧ isPrivate (selectExample true) = true ∧
    exempt103 (airport 2011 true) = true ∧ preference57 (airport 2010 true) = 0 ∧
    preference57 (airport 2011 true) = 130000 := by decide +kernel

end TaxLaw.Alt
