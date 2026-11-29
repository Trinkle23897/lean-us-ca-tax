import TaxLaw.EnrollmentRules
namespace TaxLaw.HealthPlans
open SourceReading Procedure Merchants Lean
inductive Service where
  | coveredEmergency | coveredNonemergency | airAmbulance | neither
  deriving Repr,DecidableEq,ToJson,FromJson
/-- Outside contacts and clinical facts are classified before entry.
    No copays, multiple episodes or inexact fractional cents. -/
structure Bill where
  scope : Scope
  kind : Service
  coveredBenefitIfInNetwork : Bool
  outsideProvider : Bool
  participatingFacilityVisit : Bool
  validConsentExceptionForNonemergency : Bool
  allPayerModelApproved? : Option Nat
  specifiedStateLawAmount? : Option Nat
  billedCents : Nat
  qpaCents : Nat
  remainingDeductible : Nat
  coinsuranceBps : Nat
  remainingOutOfPocket : Nat
  settledOutOfNetworkRate : Nat
  initialPlanPayment : Nat
  applicableYear2025ProtectedStatusAmountsAndInNetworkFormulaConfirmed : Bool
  deriving Repr, ToJson, FromJson
def gate (q : Bill) :=
 applies 9816 q.scope && q.outsideProvider && q.coveredBenefitIfInNetwork &&
 (q.kind==.coveredEmergency || q.kind==.airAmbulance ||
    (q.kind==.coveredNonemergency && q.participatingFacilityVisit && !q.validConsentExceptionForNonemergency))
def patientBase (q : Bill) :=
 let base := min q.billedCents q.qpaCents
 if q.kind==.airAmbulance then base
 else q.allPayerModelApproved?.getD (q.specifiedStateLawAmount?.getD base)
def deductible (q : Bill) := min (patientBase q) q.remainingDeductible
def portion (q : Bill) := (patientBase q - deductible q) * q.coinsuranceBps
def cost (q : Bill) := min q.remainingOutOfPocket (deductible q + portion q / 10000)
def additional (q : Bill) := q.settledOutOfNetworkRate - cost q - q.initialPlanPayment
theorem patient_independent (q : Bill) (settled : Nat) :
    cost {q with settledOutOfNetworkRate := settled} = cost q := rfl
theorem bill_balances (q : Bill) (h : cost q + q.initialPlanPayment ≤ q.settledOutOfNetworkRate) :
    cost q + q.initialPlanPayment + additional q = q.settledOutOfNetworkRate := by
 unfold additional; omega
structure Split where
  patientBaseCents : Nat
  patientInNetworkShareCents : Nat
  totalPlanPaymentCents : Nat
  additionalPlanPaymentCents : Nat
  initialPaymentOrDenialDays : Nat
  deriving Repr, ToJson, DecidableEq
def amount (q : Bill) : Split :=
 ⟨patientBase q,cost q,q.settledOutOfNetworkRate-cost q,additional q,30⟩
def wellFormed (q : Bill) :=
  q.applicableYear2025ProtectedStatusAmountsAndInNetworkFormulaConfirmed &&
  q.coinsuranceBps≤10000 && portion q % 10000 == 0 &&
  cost q + q.initialPlanPayment ≤ q.settledOutOfNetworkRate
def providerPayment : Article "US:9816" :=
 ⟨direct (fun q => wellFormed q && gate q && q.kind != .airAmbulance) amount⟩
def ambulance : Article "US:9817" :=
 ⟨direct (fun q => wellFormed q && gate q && q.kind==.airAmbulance) amount⟩
structure ProtectedSplit where
  protectedAmount : Option Split
  deriving Repr, ToJson, DecidableEq
def allocate (q : Bill) : Except String ProtectedSplit :=
 if !wellFormed q then .error "Verify plan, service, federal rule, state priority and exact amounts. Review overpayment separately."
 else .ok ⟨if gate q then some (amount q) else none⟩
def oneBill (kind : Service) (consent : Bool) (billed settled : Nat) : Bill :=
  ⟨ordinary 30,kind,true,true,true,consent,none,none,billed,100000,10000,2000,50000,settled,30000,true⟩
end TaxLaw.HealthPlans
