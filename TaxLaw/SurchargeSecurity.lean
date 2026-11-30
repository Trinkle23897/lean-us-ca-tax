import TaxLaw.FederalRateYears
import TaxLaw.EnergyAccounts
import TaxLaw.TelephoneFunds

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open California (Date)

inductive SurchargeDeposit where
  | cash | insuredDeposit | qualifyingAdmittedBond | other
  deriving DecidableEq, Repr, ToJson, FromJson
structure AgencySecurity where
  subjectToPart : Bool
  necessary : Bool
  timelyForThreeYearsBeforeEffectiveDate : Bool
  timelySinceRegistrationByJuly31_1998 : Bool
  breachedSubsequently : Bool
  monthly : Bool
  periodAverageCents : Nat
  requestedCents : Nat
  form : SurchargeDeposit
  heldCents : Nat
  consecutiveCompliantMonths : Nat
  discontinued : Option Date
  appliedToLiabilityCents : Nat
  deriving Repr, ToJson, FromJson

def priorCompliance (x : AgencySecurity) :=
  (x.timelyForThreeYearsBeforeEffectiveDate || x.timelySinceRegistrationByJuly31_1998) && !x.breachedSubsequently
def applicableSecurity (x : AgencySecurity) :=
  x.subjectToPart && x.necessary && !priorCompliance x
def securityCap (telephone : Bool) (x : AgencySecurity) : Option Nat :=
  if !x.monthly then some (2*x.periodAverageCents)
  else if telephone then some (3*x.periodAverageCents)
  else none
def lawfulSecurity (telephone : Bool) (x : AgencySecurity) :=
  applicableSecurity x && x.form != .other && (securityCap telephone x).any (x.requestedCents ≤ ·)
def securityRelease (x : AgencySecurity) :=
  x.heldCents > 0 && x.consecutiveCompliantMonths ≥ 36

def agencySecurityLines (telephone : Bool) (x : AgencySecurity) : List EstimateLine :=
  let cap := securityCap telephone x
  let require := applicableSecurity x
  let applied := x.appliedToLiabilityCents > 0 && x.appliedToLiabilityCents ≤ x.heldCents &&
    (x.form == .cash || x.form == .insuredDeposit) && x.discontinued.any Date.valid
  [taxUnless (x.subjectToPart && x.necessary) (priorCompliance x) "Agency may require security held in trust for this part." ++
    installmentLine (require && cap.isSome) (cap.getD 0) ++
    installmentLine (lawfulSecurity telephone x) x.requestedCents ++
    taxLine (securityRelease x) "Release security after three years of timely returns and payments." ++
    missingEstimate (require && cap.isNone) "Verify the period. This provision gives a ceiling for quarterly filers.",
   installmentLine applied x.appliedToLiabilityCents ++
    quarterDate applied (x.discontinued.getD ⟨0,0,0⟩),
   taxUnless (x.timelyForThreeYearsBeforeEffectiveDate || x.timelySinceRegistrationByJuly31_1998)
     x.breachedSubsequently "Historical compliance exemption applies."]

def emergencyLines (asOf : Date) : List EstimateLine :=
  [taxLine asOf.valid "Surcharge is a state tax." ++
   taxLine (asOf.valid && asOf.stamp ≥ 20230101) "911 and 988 are two separate charges."]

structure Surcharges41024 where
  userInState : Bool
  assessedCents : Nat
  paidDirectCents : Nat
  paidSupplierCents : Nat
  registeredSupplier : Bool
  supplierRemittedCents : Nat
  previousRefusalsSameUserCents : List Nat
  currentRefusalCents : Nat
  deriving Repr, ToJson, FromJson

def userOwes (s : Surcharges41024) :=
  s.assessedCents - s.paidDirectCents -
    (if s.registeredSupplier then s.paidSupplierCents else min s.paidSupplierCents s.supplierRemittedCents)
def supplierOwes (s : Surcharges41024) := s.paidSupplierCents - s.supplierRemittedCents
def refused (s : Surcharges41024) := s.previousRefusalsSameUserCents.sum+s.currentRefusalCents
def telephoneLines (s : Surcharges41024) : List EstimateLine :=
  let applies := s.userInState && s.supplierRemittedCents ≤ s.paidSupplierCents &&
    s.paidDirectCents+s.paidSupplierCents+s.currentRefusalCents ≤ s.assessedCents
  let report := applies && refused s ≥ 300
  [installmentLine applies (userOwes s) ++ missingEstimate (s.userInState && !applies) "Reconcile remittances and user payments.",
   installmentLine applies (supplierOwes s) ++ taxLine applies "Supplier need not sue for collection." ++
     installmentLine report (refused s) ++ taxLine report "Report cumulative refusals with name, address and reasons."]

theorem registered_payment (s : Surcharges41024) (h : s.registeredSupplier = true)
    (paid : s.paidDirectCents+s.paidSupplierCents=s.assessedCents) :
    userOwes s = 0 ∧ supplierOwes s = s.paidSupplierCents-s.supplierRemittedCents := by
  unfold userOwes supplierOwes
  rw [h]
  simp
  omega

structure RequiredReturns where
  refusalOffenses : Nat
  courtOrderedFineCents : Nat
  investigationAndProsecutionCents : Nat
  deriving Repr, ToJson, FromJson
def refusalLines (x : RequiredReturns) : List EstimateLine :=
  let n := x.refusalOffenses
  let cap := 50000*n
  [taxLine (n > 0) "Misdemeanor on refusal to furnish a required return, supplement or other required data." ++
   installmentLine (n > 0) cap ++ installmentLine (n > 0 && x.courtOrderedFineCents ≤ cap)
    (x.courtOrderedFineCents + x.investigationAndProsecutionCents)]

def rateEffective (d : Date) (first : Date) (meaning : String) : List EstimateLine :=
  [quarterDate true first ++ taxLine (d.valid && d.stamp ≥ first.stamp) meaning]

def electricSecurity : AgencySecurity :=
  ⟨true,true,false,true,true,false,100000,200000,.insuredDeposit,200000,12,some ⟨2025,10,1⟩,35000⟩
def emergencyBill : Surcharges41024 := ⟨true,2000,0,1900,true,500,[75,125],100⟩

end TaxLaw.IncomeDeductionsLaw
