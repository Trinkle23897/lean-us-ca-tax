import TaxLaw.TwoPaychecks
namespace TaxLaw.Payroll
open Lean SourceReading

def instrumentality (referenceToChargingOrPriorProvision : Bool) :=
  referenceToChargingOrPriorProvision
def employerShield : Article "US:3112" :=
  ⟨direct (fun v : Bool × Bool => v.1) (fun v => instrumentality v.2)⟩
def unemploymentShield : Article "US:3308" :=
  ⟨direct (fun v : Bool × Bool => v.1) (fun v => instrumentality v.2)⟩
inductive PublicService where
  | controllingFederal | internationalTransfer3121y | coastGuardFacility
  | stateMedicare | guam | americanSamoa | district
  deriving DecidableEq
inductive Authority where
  | headOrDesignee | headOfTransferringAgency | departmentSecretaryOrDesignee
  | governorOrDesignee | mayorOrDesignee
  deriving DecidableEq
def authority : PublicService → Authority
  | .controllingFederal | .stateMedicare => .headOrDesignee
  | .internationalTransfer3121y => .headOfTransferringAgency
  | .coastGuardFacility => .departmentSecretaryOrDesignee
  | .guam | .americanSamoa => .governorOrDesignee
  | .district => .mayorOrDesignee
def federalService (s : PublicService) :=
  [.controllingFederal,.internationalTransfer3121y,.coastGuardFacility].contains s
def federalHead : Article "US:3122" := ⟨direct federalService authority⟩
def stateHead : Article "US:3125" :=
  ⟨direct (fun s => !federalService s) (fun s => (authority s,
    if s == .stateMedicare then "Medicare only" else "chapter 21",
    "may disregard base on employer payment for administrative convenience"))⟩
structure Officer where
  officerOrEmployee : Bool
  controlsPay : Bool
  appropriatelyDesignated : Bool
def mayFile (x : Officer) := x.officerOrEmployee && (x.controlsPay || x.appropriatelyDesignated)
def stateReturn : Article "US:3126" := ⟨direct (fun _ : Officer => true) mayFile⟩
def publicWithheld : Article "US:3404" := ⟨direct (fun _ : Officer => true) mayFile⟩
def uncollectedReport : Article "US:3124" :=
  ⟨direct (fun _ : Nat => true) (fun (lastYear : Nat) => (lastYear+3,"3121(b)(9) loss in annual report"))⟩
structure Deducted where
  statuteRequiresOrPermits : Bool
  payableToFederalStateOrSubdivision : Bool
  amount : Nat
  on : Date
def deemed := direct (fun x : Deducted => x.statuteRequiresOrPermits &&
       x.payableToFederalStateOrSubdivision && x.on.valid) (fun x => (x.on,x.amount))
def ficaPayment : Article "US:3123" := ⟨deemed⟩
def futaPayment : Article "US:3307" := ⟨deemed⟩
def collect : Article "US:3501" :=
  ⟨direct (fun _ : Bool => true) (fun noncash : Bool =>
     ("Treasury receipts", if noncash then some "Employer on prescribed schedule" else none))⟩
def caption (c : Nat) (v : String) :=
  direct (fun n : Nat => n == c) (fun _ => v)
def nameFica : Article "US:3128" := ⟨caption 21 "Federal Insurance Contributions Act"⟩
def nameFuta : Article "US:3311" := ⟨caption 23 "Federal Unemployment Tax Act"⟩
def nameRail : Article "US:3233" := ⟨caption 22 "Railroad Retirement Tax Act"⟩

structure Application where
  approvedWithEvidenceWaiverFindingsAndNoBenefits : Bool
  filedQuarter : Nat
  firstWholeQualifyingAfter : Nat
  firstFailureOfQualificationOrSectFinding : Option Nat
def current (q : Nat) (a : Application) :=
  a.approvedWithEvidenceWaiverFindingsAndNoBenefits && a.firstWholeQualifyingAfter > a.filedQuarter &&
  a.firstWholeQualifyingAfter ≤ q && !(a.firstFailureOfQualificationOrSectFinding.any (· ≤ q))
structure TaxPair where
  worker : Application
  employerOrEveryPartner : List Application
  quarter : Nat
def bothRespected (x : TaxPair) :=
  current x.quarter x.worker && !x.employerOrEveryPartner.isEmpty &&
      x.employerOrEveryPartner.all (current x.quarter)
def bothExempt : Article "US:3127" :=
  ⟨direct bothRespected (fun _ => ("employee exempt 3101","employer exempt 3111"))⟩
theorem one_partner_blocks (x : TaxPair) (p : Application)
    (partner : p ∈ x.employerOrEveryPartner) (no : current x.quarter p = false) :
    bothRespected x = false := by
  simp only [← Bool.not_eq_true,Bool.and_eq_true,bothRespected,List.all_eq_true]; grind
theorem cannot_backdate (q : Nat) (a : Application) (h : q ≤ a.filedQuarter) :
    current q a = false := by
  simp [current]; omega
end TaxLaw.Payroll
