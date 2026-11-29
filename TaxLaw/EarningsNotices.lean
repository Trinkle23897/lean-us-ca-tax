import TaxLaw.ErrantRefund
namespace TaxLaw.ReleaseRefund
open SourceReading Procedure Merchants Lean
def notificationTitle : Article "CA:19850" :=
  ⟨onFacts (fun _ : Unit => "Earned Income Tax Credit Information Act")⟩
def informationAct : Article "CA:19851" :=
  ⟨direct (fun permitted195513 : Bool => permitted195513)
    (fun _ => "Facilitate information about federal and state credits under (d).")⟩
inductive Delivery where
  | hand | mailedToLastKnownAddress | agreedEmailImage | electronicOther | postingOrOfficeMail
  deriving Repr,DecidableEq,ToJson,FromJson
structure Communication where
  delivery : Delivery
  sent : Date
  contentSubstantially19854 : Bool
  deriving Repr,ToJson,FromJson
structure WageMessages where
  caEmployerRequiredToProvideUI : Bool
  coveredEmployeeUI : Bool
  employeeOptedInAffirmativelyWrittenOrAcknowledged : Bool
  retaliationForNotOptingIn : Bool
  wageSummary : Date
  initial : Option Communication
  again : Option Communication
  deriving Repr,ToJson,FromJson
def bothCovered (e : WageMessages) := e.caEmployerRequiredToProvideUI && e.coveredEmployeeUI
def classUI : Article "CA:19852" := ⟨onFacts bothCovered⟩
def physical (m : Communication) := m.delivery == .hand || m.delivery == .mailedToLastKnownAddress
def validFirst (e : WageMessages) (m : Communication) :=
  m.contentSubstantially19854 && m.sent.year≥2024 &&
    m.sent.stamp≤(days 7 e.wageSummary).stamp && e.wageSummary.stamp≤(days 7 m.sent).stamp &&
    (physical m || (m.sent.year<2029 && m.delivery==.agreedEmailImage &&
       e.employeeOptedInAffirmativelyWrittenOrAcknowledged))
def secondMessage (a : Communication) (b : Communication) :=
   b.sent.year==a.sent.year && b.sent.month==3 && b.sent.stamp≥a.sent.stamp &&
   b.delivery != .postingOrOfficeMail && b.contentSubstantially19854
structure EmployerNotice where
  required : Bool
  first : Bool
  march : Bool
  retaliationBarViolatedHere : Bool
  bothNoticesSatisfied : Bool
  deriving Repr,DecidableEq,ToJson
def confirmNotice (e : WageMessages) : EmployerNotice :=
  let employee := bothCovered e
  let first := e.initial.any (validFirst e)
  let again := e.initial.any (fun a => e.again.any (secondMessage a))
  let bad := employee && e.wageSummary.year<2029 &&
     !e.employeeOptedInAffirmativelyWrittenOrAcknowledged && e.retaliationForNotOptingIn
  ⟨employee,first,again,bad,employee && first && again⟩
def initialMessage : Article "CA:19853" :=
  ⟨direct (fun q : WageMessages => q.wageSummary.year≥2024 && q.wageSummary.year<2029) confirmNotice⟩
def replacementMessage : Article "CA:19853" :=
  ⟨direct (fun q : WageMessages => q.wageSummary.year≥2029) confirmNotice⟩
def substantial : Article "CA:19854" :=
  ⟨direct (fun q : Communication => q.sent.year≥2024) Communication.contentSubstantially19854⟩
theorem no_automatic_consent (x : WageMessages) (m : Communication)
  (e : m.delivery = .agreedEmailImage) (n : x.employeeOptedInAffirmativelyWrittenOrAcknowledged=false) :
    validFirst x m=false := by simp [validFirst,e,n,physical]
theorem change_of_digital_rule (x : WageMessages) (m : Communication)
 (e : m.delivery = .agreedEmailImage) (y : m.sent.year≥2029) :
    validFirst x m=false := by simp [validFirst,e,physical,Nat.not_lt.mpr y]
def messages (x : WageMessages) : Except String EmployerNotice :=
  if !x.wageSummary.valid || x.wageSummary.year !=2026 ||
     [x.initial,x.again].any (fun q => q.any (fun m => !m.sent.valid || m.sent.year !=2026)) then
    .error "Use only 2026 notices for 2025 wages and verified channels, content and consent."
  else .ok (confirmNotice x)
def notified (consent : Bool) (n : Nat) : WageMessages :=
  let first : Date := ⟨2026,1,21⟩
  ⟨true,true,consent,false,first,some ⟨.agreedEmailImage,days n first,true⟩,
     some ⟨.electronicOther,⟨2026,3,4⟩,true⟩⟩
structure SettlementPayment where
  yearBegins : Nat
  namedFundOrSuccessor : Bool
  federalOrStateSuitFundOtherSpecifiedPlaintiff : Bool
  distribution : Nat
def settlementTax (x : SettlementPayment) :=
  2026≤x.yearBegins && x.yearBegins<2030 && (x.namedFundOrSuccessor || x.federalOrStateSuitFundOtherSpecifiedPlaintiff)
def settlementFund : Article "CA:22000" :=
  ⟨direct settlementTax (fun q =>
     (q.distribution,"Additional tax at 100%, exclude taxed payment from income. No ordinary deductions or credits."))⟩
theorem no_settlement_tax_2025 (x : SettlementPayment) (y : x.yearBegins=2025) :
    settlementTax x=false := by simp [settlementTax,y]
end TaxLaw.ReleaseRefund
