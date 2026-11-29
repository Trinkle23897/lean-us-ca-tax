import TaxLaw.PastOwner
namespace TaxLaw.Weather
open SourceReading Procedure Merchants Lean
structure Delinquencies where
  eligible : Bool
  unpaidAt5April10 : Nat
  delinquentAt5April10 : Nat
  collectedToCertification : Nat
  bp1982 : Nat
  bp1983 : Nat
  bp1984 : Nat
  certified : Bool
def certifyStorm : Article "CA:182" :=
  ⟨direct Delinquencies.eligible (fun r => (19860531,
    r.delinquentAt5April10-r.collectedToCertification,r.bp1982,r.bp1983,r.bp1984))⟩
def allocated86 : Article "CA:183" :=
  ⟨direct (fun r : Delinquencies => r.eligible && r.certified &&
    max r.bp1982 (max r.bp1983 r.bp1984) ≤ 10000)
   (fun r => (r.unpaidAt5April10*(30000-(r.bp1982+r.bp1983+r.bp1984)),30000,
     "Finance certifies to Controller who allocates within 10 working days of receipt"))⟩
def report (byDate : Nat) := direct (fun eligibleAndAmount : Bool × Nat => eligibleAndAmount.1)
   (fun q => (byDate,q.2,"Collector certifies to Director of Finance"))
-- The supplemental inputs cover only claims under the ordinance submitted by 5pm on the statutory date.
def supplementary86 : Article "CA:182.5" := ⟨report 19860501⟩
def supplementary89 : Article "CA:197.3" := ⟨report 19900131⟩
def firstInstalment89 : Article "CA:197.2" := ⟨report 19900115⟩
def allocation (daysToVerifyAndCertify : Option Nat) :=
  direct (fun certifiedAmount : Bool × Nat => certifiedAmount.1)
    (fun q => (q.2,daysToVerifyAndCertify,"Controller allocates within 10 working days of Finance certificate receipt"))
def after182_5 : Article "CA:184" := ⟨allocation none⟩
def after197_2 : Article "CA:197.4" := ⟨allocation (some 30)⟩
def settlement (whenDue : Nat) (negativeProvision : Bool) :=
  direct (fun eligibleAllocatedLoss : Bool × Nat × Nat => eligibleAllocatedLoss.1)
     (fun q => (whenDue, (q.2.1 : Int) - q.2.2,
       if negativeProvision then some (q.2.2-q.2.1) else none))
def recover86 : Article "CA:187" := ⟨settlement 19861231 true⟩
def recover86Added : Article "CA:187.5" := ⟨settlement 19861231 false⟩
def recover89 : Article "CA:197.5" := ⟨settlement 19901231 true⟩
def recover89Added : Article "CA:197.6" := ⟨settlement 19901231 true⟩
def auditAgency := onFacts (fun _ : Unit => "Chapter allocations and repayments subject to Controller review and audit")
def audit86 : Article "CA:188" := ⟨auditAgency⟩
def audit89 : Article "CA:197.8" := ⟨auditAgency⟩
def guidance (board : String) :=
  onFacts (fun _ : Unit => (board,"Shall establish guidelines including allocation claim review. No OAL approval or review."))
def standards86 : Article "CA:188.5" := ⟨guidance "Finance and Controller"⟩
def standards89 : Article "CA:198" := ⟨guidance "Finance"⟩
def outreach86 : Article "CA:189" := ⟨direct (fun eligibleCounty : Bool => eligibleCounty)
    (fun _ => "Every reasonable effort to inform eligible owners of benefits")⟩
def purpose86 : Article "CA:190" := ⟨onFacts (fun _ : Unit =>
   "Immediate February 1986 storm and flood relief with protected local operating revenue for 1985–86")⟩
end TaxLaw.Weather
