import TaxLaw.Premises

namespace TaxLaw.Permits
open SourceReading California

-- Article 4 cannot be applied solely on the existence of its
-- printed text. Subject.governing must include an independent
-- determination of approval, effect and any sunset. No assumption
-- is made that the tax is collectible in 2025.
structure Authorization where
  granted : Date
  implementation : Date
  received : Date
  specifiedFinalAdverseDecision : Option Date

def ihssEnd (x : Authorization) :=
  x.specifiedFinalAdverseDecision.map fun d => SalesAct.nextQuarter (Statute.plusDays 30 d)

def repeal (x : Authorization) := (ihssEnd x).map (fun d => (⟨d.year+1,1,1⟩:Date))
def active (x : Authorization) (d : Date) :=
  max 20120101 x.implementation.stamp ≤ d.stamp && !(ihssEnd x).any (fun stop => stop.stamp ≤ d.stamp)
def collectible (x : Authorization) (d : Date) := max x.granted.stamp x.received.stamp ≤ d.stamp && active x d

theorem approval_before_collection (x : Authorization) (d : Date) (early : d.stamp < x.received.stamp) :
    collectible x d = false := by
  have h : ¬max x.granted.stamp x.received.stamp ≤ d.stamp := by omega
  simp [collectible,h]

inductive Services where
  | domestic | cleaning | accompaniment | yard | supervision | teachReduction
  | personalCareListed | qualifiedParamedical | other
  deriving DecidableEq

inductive Organizer where
  | stateDSS | publicOrNonprofitCounty | nongovernment | notSeller
  deriving DecidableEq

structure Support where
  approval : Option Authorization
  d : Date
  seller : Organizer
  nongovernmentalArrangesAll : Bool
  naturalProviderAuthorizedAll : Bool
  recipientNaturalInCA : Bool
  service : Services
  considerationCashPlusKindCents : Nat
  supplement12306_6Cents : Nat
  article1PlusConstitutionPPM : Nat

def parties (s : Support) :=
  let directed := s.seller == .nongovernment && s.nongovernmentalArrangesAll
  (directed,!directed && s.naturalProviderAuthorizedAll)

def receipts (s : Support) := s.considerationCashPlusKindCents - s.supplement12306_6Cents
def supportTax (s : Support) :=
  s.approval.map fun a =>
    let sold := s.recipientNaturalInCA && s.service != .other && ((parties s).1 || (parties s).2)
    (if active a s.d && sold then ppm (receipts s) s.article1PlusConstitutionPPM else 0,collectible a s.d)

def definitions : Article "CA:6150" := ⟨direct (fun _ => true)
   (fun p => (parties p,p.seller != .notSeller,receipts p,p.recipientNaturalInCA && p.service != .other))⟩
def extension : Article "CA:6151" := ⟨direct (fun _ => true) supportTax⟩

theorem no_assumed_approval (s : Support) (absent : s.approval = none) :
    supportTax s = none := by simp [supportTax,absent]
theorem directed_provider (s : Support) (yes : (parties s).1 = true) :
    (parties s).2 = false := by simp [parties] at *; grind

def isSeller (s : Organizer) := s != .notSeller
def collectFromProvider : Article "CA:6152" := ⟨direct isSeller
   (fun _ => "Register, collect from provider, report and pay board.")⟩
def prepayDeadline : Article "CA:6154" := ⟨direct (fun _ : Authorization => true)
  (fun a => ("Apply §§6470 ff. to sellers from date no later than",Procedure.months a.granted 3))⟩
def supportApplication : Article "CA:6156" := ⟨direct isSeller
  (fun _ => "State active arrangement of retail support services in §6066 application.")⟩
def numberIssued (s : Organizer) (p : Application) :=
   if s == .stateDSS then min 1 (issue p) else issue p
def department : Article "CA:6158" := ⟨direct
   (fun p : Organizer × Application => isSeller p.1) (fun p => numberIssued p.1 p.2)⟩
def inactiveSupport : Article "CA:6160" := ⟨direct (fun activelyArranging : Bool => !activelyArranging)
    (fun _ => "Surrender forthwith for cancellation. Board may revoke.")⟩
def asRetailer : Article "CA:6162" := ⟨direct isSeller (fun _ => "Treat seller as retailer under §6486.")⟩
def retention : Article "CA:6164" := ⟨direct (fun sellerOrProvider : Bool => sellerOrProvider)
    (fun _ => "Keep records, receipts, invoices and pertinent papers as required.")⟩
def inspection : Article "CA:6166" := ⟨direct (fun agencyOrWrittenAuthority : Bool => agencyOrWrittenAuthority)
    (fun _ => "May examine seller/provider books, papers, records and equipment. Investigate seller's business under §7054.")⟩
def assuranceFund : Article "CA:6168" := ⟨direct (fun _ : Int × Int × Int => true)
   (fun p => (p.1-p.2.1+p.2.2,
     "Personal Care IHSS Quality Assurance Revenue Fund. Net receipts plus increments, continuously appropriated to DSS for W&I §12306.6."))⟩
def conditions : Article "CA:6170" := ⟨direct (fun _ : Authorization => true)
   (fun x => (Statute.plusDays 10 x.granted,x.specifiedFinalAdverseDecision.map (Statute.plusDays 10),
     ihssEnd x,"DHCS notifies Board and committees, Finance notifies Board of adverse decision."))⟩
def sunset : Article "CA:6172" := ⟨direct (fun _ => true) repeal⟩

theorem one_permit (p : Application) : numberIssued .stateDSS p ≤ 1 := by
  simp [numberIssued]; omega

end TaxLaw.Permits
