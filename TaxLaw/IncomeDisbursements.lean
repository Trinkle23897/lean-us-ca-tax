import TaxLaw.ShortForm
namespace TaxLaw.TaxableYear
open SourceReading Procedure Merchants Lean
inductive PaymentSource where
 | ordinaryPIT | ordinaryCIT | partnership17935 | company17941 | partnership17948
 | fee19532 | fee19561 | special23305e | behavioralDeposit
 deriving DecidableEq
inductive Routed where
 | personal | corporation | generalCosts | behavioral
 deriving DecidableEq
def destination : PaymentSource → Option Routed
 | .ordinaryPIT => some .personal
 | .ordinaryCIT | .partnership17935 | .company17941 | .partnership17948 => some .corporation
 | .fee19532 | .fee19561 => some .generalCosts
 | .behavioralDeposit => some .behavioral
 | .special23305e => none
def flow (f : Routed) := direct (fun p : PaymentSource => destination p == some f) (fun _ => f)
def behavioral (netReceipts : Nat) (suspended : Bool) := if suspended then 0 else 176*netReceipts
theorem separate_levy (receipts : Nat) (h : receipts>0) :
    behavioral receipts false > 100*receipts ∧ behavioral receipts true=0 := by
  simp [behavioral]; omega
def historyEITC (y : Nat) (years : List Nat) := y≥2023 && years.any (fun z => z<y && y≤z+3)
theorem only_prior (y : Nat) : historyEITC y [y] = false := by simp [historyEITC]
def simpleReason : Article "CA:19581" :=
  ⟨onFacts (fun _ : Unit => "Legislative finding favoring use of federal return figures to reduce taxpayer burden.")⟩
def copyForm : Article "CA:19582" :=
  ⟨direct (fun starts : Date => starts.year ≥ 1987)
   (fun _ => "Supply simple forms allowing federal figures or attachments and state adjustments.")⟩
def marriedLine : Article "CA:19583" :=
  ⟨direct (fun requiredMarriedForm : Bool => requiredMarriedForm)
   (fun _ => "Include warning against forging spouse signature by signature line.")⟩
def mailedForms : Article "CA:19584" :=
  ⟨direct (fun annualPersonalPacketMailed : Bool => annualPersonalPacketMailed)
    (fun _ => "Include voter registration card.")⟩
def principalResidence : Article "CA:19585" :=
  ⟨direct (fun caResidentReturn : Bool => caResidentReturn)
    (fun _ => "Provide space for principal residence address and county.")⟩
def paperlessNotification : Article "CA:19586" :=
  ⟨direct (fun q : Nat × List Nat => historyEITC q.1 q.2)
  (fun _ => "Notify of available paperless filing options and free preparation services.")⟩
def specializedMoney : Article "CA:19590" :=
  ⟨direct (fun feeUnderArticle : Bool => feeUnderArticle)
    (fun _ => "Declared outside article XIIIA section 3 tax proceeds.")⟩
def serviceFees : Article "CA:19591" :=
  ⟨direct (fun q : Bool × Bool × Bool => q.1 || (q.2.1 && q.2.2))
   (fun (_installment,_expedited,_corpRevivorExemptOrLPRevival) => "Impose regulated fee in 2025.")⟩
def reimburse : Article "CA:19592" :=
  ⟨onFacts (fun feeUnderArticle : Nat => ("Cost reimbursement",feeUnderArticle))⟩
def transmit : Article "CA:19601" :=
  ⟨onFacts (fun receipts : Nat => ("Treasurer promptly, schedules copied concurrently to Controller",receipts))⟩
def personalPart : Article "CA:19602" :=
  ⟨flow .personal⟩
def monthlyBHS : Article "CA:19602.5" :=
  ⟨direct (fun x : Bool × Bool × Nat => x.1)
    (fun (_voterApprovalOperative,suspended,net) => (behavioral net suspended,10000))⟩
def warrants : Article "CA:19603" :=
  ⟨onFacts (fun undelivered : Bool =>
    if undelivered then "Redeposit personal tax refund warrant" else "Refunds or General Fund on Controller order")⟩
def corporationPart : Article "CA:19604" :=
  ⟨direct (fun p : PaymentSource => p == .ordinaryCIT) destination⟩
def specifiedCosts : Article "CA:19605" :=
  ⟨flow .generalCosts⟩
def specialPart : Article "CA:19607" :=
  ⟨direct (fun p : PaymentSource => [PaymentSource.partnership17935,.company17941,.partnership17948].contains p)
      destination⟩
def reliefAccount : Article "CA:19611" :=
  ⟨direct (fun personalFundPaymentToPerson : Bool => personalFundPaymentToPerson)
    (fun _ => "Pay out of continuously appropriated Tax Relief and Refund Account.")⟩
end TaxLaw.TaxableYear
