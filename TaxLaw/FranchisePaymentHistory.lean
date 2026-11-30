import TaxLaw.TaxTransferRoutes

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive FilerKind where
  | individual | corporation | other
  deriving DecidableEq, Repr, ToJson, FromJson
inductive PaymentKind where
  | partEstimate | estimate19025 | extension18567 | extension18604 | other
  deriving DecidableEq, Repr, ToJson, FromJson
-- A payment made with the first triggering return belongs to that event.
-- Chronological events strictly preceding the current one govern its method.
structure Trigger where
  taxYearBegins : Date
  payment : PaymentKind
  paidCents : Nat
  originalLiabilityCents : Option Nat
  mathAdjustment19051Cents : Int
  -- Income can be negative. The income base used in the payment or tax
  -- computation must be the combined sum when reporting is mandatory.
  combinedMembersCaliforniaIncome : Option (List Int)
  computationIncome : Int
  deriving Repr, ToJson, FromJson
def returnTotal (e : Trigger) :=
  e.originalLiabilityCents.map fun n => (Int.ofNat n + e.mathAdjustment19051Cents).toNat
def aggregated (e : Trigger) :=
  e.combinedMembersCaliforniaIncome.all fun xs => !xs.isEmpty && xs.sum == e.computationIncome
def taxTriggerValid (individual : Bool) (e : Trigger) :=
  e.taxYearBegins.valid && (individual || aggregated e) &&
    (match e.originalLiabilityCents with
     | some n => decide (0 ≤ Int.ofNat n + e.mathAdjustment19051Cents)
     | none => e.mathAdjustment19051Cents == 0)
def filerInPeriod (individual : Bool) (k : FilerKind) (e : Trigger) :=
  if individual then k == .individual && e.taxYearBegins.year ≥ 2009
  else k == .corporation && e.taxYearBegins.year ≥ 1991
def paymentThreshold (individual : Bool) (e : Trigger) :=
  if individual || e.taxYearBegins.year ≥ 1995 then 2000000 else 5000000
def installmentKind (individual : Bool) (p : PaymentKind) :=
  if individual then p == .partEstimate || p == .extension18567
  else p == .estimate19025 || p == .extension18604
def crossesInstallment (individual : Bool) (k : FilerKind) (e : Trigger) :=
  filerInPeriod individual k e && installmentKind individual e.payment &&
    e.paidCents > paymentThreshold individual e
def crossesReturn (individual : Bool) (k : FilerKind) (e : Trigger) :=
  filerInPeriod individual k e && (returnTotal e).any (· > 4 * paymentThreshold individual e)
def crossesEither (individual : Bool) (k : FilerKind) (e : Trigger) :=
  crossesInstallment individual k e || crossesReturn individual k e

inductive HistoryEvent where
  | remittance (facts : Trigger)
  | permission (requested granted : Bool)
  | discontinue (immediatelyPrecedingYearBegins : Date) (inPrescribedManner : Bool)
  deriving Repr, ToJson, FromJson
structure RemitState where
  required : Bool
  thresholdYears : List Date
  deriving Repr, DecidableEq
def processPaymentEvent (individual : Bool) (k : FilerKind) (s : RemitState)
    (e : HistoryEvent) : Option RemitState := do
  match e with
  | .remittance info =>
    guard (taxTriggerValid individual info)
    if crossesEither individual k info then return ⟨true,info.taxYearBegins :: s.thresholdYears⟩
    return s
  | .permission requested granted =>
    return {s with required := s.required || (!individual && requested && granted)}
  | .discontinue prior form =>
    guard prior.valid
    return {s with required := s.required && (!form || s.thresholdYears.contains prior)}

structure Waiver where
  requested : Bool
  boardFoundAmountsUnrepresentative : Bool
  actuallyGranted : Bool
  inWriting : Bool
  termsRequireThisMethodNow : Bool
  deriving Repr, ToJson, FromJson
def waiverEffective (individual : Bool) (w : Waiver) :=
  w.requested && w.boardFoundAmountsUnrepresentative && w.actuallyGranted &&
    (!individual || w.inWriting)
inductive ApplicationMethod where
  | electronicApplication | telephone | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure FranchiseRemittance where
  person : FilerKind
  part102Payment : Bool
  paidOn : Date
  precedingYearForElection : Date
  completeHistoryEarliestFirst : List HistoryEvent
  current : Trigger
  waiver : Option Waiver
  method : ApplicationMethod
  ftbProvidesApplication : Bool
  phoneAuthorizesFinancialInstitution : Bool
  prescribedAdditionalProcedures : Bool
  order : BankOrder
  stateAccountSettlement : Option Merchants.BankDay
  reasonableCauseShown : Bool
  willfulNeglect : Bool
  deriving Repr, ToJson, FromJson
def franchisePrior (individual : Bool) (q : FranchiseRemittance) :=
  q.completeHistoryEarliestFirst.foldlM (processPaymentEvent individual q.person) ⟨false,[]⟩
def remittanceApplies (individual : Bool) (q : FranchiseRemittance) :=
  q.part102Payment && (!individual || (q.person == .individual && q.paidOn.year ≥ 2009))
def methodNeeded (individual : Bool) (q : FranchiseRemittance) : Option Bool := do
  guard q.paidOn.valid
  if !remittanceApplies individual q then return false
  let prior ← franchisePrior individual q
  if !prior.required then return false
  return ((q.waiver.filter (waiverEffective individual)).map Waiver.termsRequireThisMethodNow).getD true
def electronicApplication (q : FranchiseRemittance) :=
  q.ftbProvidesApplication && (q.method == .electronicApplication ||
      (q.method == .telephone && q.phoneAuthorizesFinancialInstitution))
def properPayment (individual : Bool) (q : FranchiseRemittance) :=
  q.prescribedAdditionalProcedures && (if individual then electronicApplication q
                                       else authorizedRoute true q.order)
def methodPenalty100 (individual : Bool) (q : FranchiseRemittance) : Option Nat := do
  let required ← methodNeeded individual q
  if !required || properPayment individual q || (q.reasonableCauseShown && !q.willfulNeglect) then return 0
  return q.current.paidCents * (if individual then 1 else 10)
def noPriorThreshold (q : FranchiseRemittance) (s : RemitState) :=
  s.required && q.precedingYearForElection.valid && q.precedingYearForElection.stamp < q.paidOn.stamp &&
    !s.thresholdYears.contains q.precedingYearForElection
def cents100 (n : Nat) : Effect :=
  if n % 100 == 0 then .cents (n/100) else .instruction (toString n ++ "/100 cents")
def paymentHistoryRows (src : String) (individual : Bool) (q : FranchiseRemittance) : Plan Effect :=
  let prior := franchisePrior individual q
  let required := methodNeeded individual q
  let eligible := remittanceApplies individual q
  let previously := eligible && prior.any RemitState.required
  let e := q.current
  let valid := q.paidOn.valid && taxTriggerValid individual e
  let triggers := valid && eligible && crossesEither individual q.person e
  let payment := methodPenalty100 individual q
  let granted := q.waiver.any (waiverEffective individual)
  let first := [
    [clause (required == some true) False (Effect.instruction (if individual then
       "Use the FTB electronic payment procedure regardless of taxable year."
       else "Use EFT under Commercial Code Division 11 regardless of taxable year.")),
     clause (triggers && !previously && prior.isSome) False
       (.instruction "First trigger makes subsequent payments subject to electronic remittance."),
     clause (required.isNone || !valid) False (.review "Check payment history, tax periods, combined income and the original return.")],
    directRow (valid && eligible && crossesInstallment individual q.person e) "Single qualifying installment or extension exceeds the payment threshold.",
    directRow (valid && eligible && crossesReturn individual q.person e) "Original liability after the §19051 adjustment exceeds the return threshold."]
  let voluntary := directRow (!individual) "Any taxpayer may request permission. A grant triggers mandatory EFT."
  let common := [
    directRow (eligible && prior.any (noPriorThreshold q))
       "May discontinue by a prescribed election if the preceding taxable year met neither threshold.",
    [clause (payment.any (· > 0)) False (cents100 (payment.getD 0)),
     clause (payment.any (· > 0)) False (.rate (if individual then 100 else 1000) 1),
     clause (required == some true && q.reasonableCauseShown && !q.willfulNeglect) False
       (.instruction "Reasonable cause without willful neglect excuses the wrong-method penalty.")],
    [clause previously False (.instruction "May request a waiver based on the FTB finding that excess amounts were unrepresentative."),
     clause (previously && granted) False (.instruction "Apply the waiver's terms to subsequent payments."),
     clause (individual && q.waiver.any (fun w => w.actuallyGranted && !w.inWriting)) False
       (.instruction "An individual waiver must be in writing.")]]
  let personal := [
    directRow true "Exempt FTB actions under (a) from Government Code §11340 ff.",
    directRow eligible "Use the section's electronic payment and telephone definitions.",
    directRow (electronicApplication q) "FTB-provided electronic payment application.",
    directRow (q.method == .telephone && q.phoneAuthorizesFinancialInstitution)
       "Telephone authorization of a financial institution transfer."]
  let eft := authorizedRoute true q.order
  let completion := q.stateAccountSettlement.bind transferDate
  let corporate := [
    [clause True False (.instruction "FTB shall accept EFT by January 1, 1993. Apply any additional FTB procedures."),
     clause (eft && completion.isSome) False (.instruction ("Deemed payment date " ++
       toString ((completion.map Date.stamp).getD 0))),
     clause (eft && (completion.isNone || completion != some q.paidOn)) False
       (.review "Verify completion against initiation, the next banking day and settlement to the state demand account.")],
    directRow true "Apply the statutory EFT procedures."] ++ transferDefinition src true q.order ++ [[
    clause e.combinedMembersCaliforniaIncome.isSome False (.instruction "Compute payment and liability as one taxpayer on combined California income."),
    clause (e.combinedMembersCaliforniaIncome.any (fun xs => !xs.isEmpty)) False (.instruction
      ("Combined income in cents " ++ toString (e.combinedMembersCaliforniaIncome.getD []).sum)),
    clause (!aggregated e) False (.review "Recompute using the combined report before testing either threshold.")]]
  ⟨src,first ++ (if individual then [] else [voluntary]) ++ common ++ (if individual then personal else corporate)⟩

def firstEstimate : FranchiseRemittance :=
  ⟨.individual,true,⟨2025,1,1⟩,⟨2024,1,1⟩,[],
    ⟨⟨2025,1,1⟩,.partEstimate,2000001,none,0,none,0⟩,none,.other,false,false,true,
    {orderedDebit with paperOrigin := true},none,false,false⟩
def previouslyTriggered : FranchiseRemittance :=
  {firstEstimate with
    completeHistoryEarliestFirst := [.remittance firstEstimate.current]
    current := {firstEstimate.current with paidCents := 1500}}
theorem first_estimate_and_waiver :
    let q := previouslyTriggered
    methodPenalty100 true firstEstimate = some 0 ∧
    methodPenalty100 true q = some 1500 ∧
    methodPenalty100 true {q with waiver := some ⟨true,true,true,true,false⟩} = some 0 ∧
    methodPenalty100 true {q with waiver := some ⟨true,true,true,false,false⟩} = some 1500 ∧
    crossesEither true .individual {firstEstimate.current with paidCents := 2000000} = false :=
    by decide +kernel
theorem adjusted_combined_report_and_election :
    let year : Date := ⟨2024,1,1⟩
    let r : Trigger := ⟨year,.other,0,some 7999800,201,some [1000000,-200000],800000⟩
    let q := {previouslyTriggered with
      person := .corporation
      completeHistoryEarliestFirst := [.remittance r,.discontinue year true]}
    methodPenalty100 false q = some 15000 ∧
    methodNeeded false {q with completeHistoryEarliestFirst := [.remittance {r with computationIncome := 1000000}]} = none ∧
    methodNeeded false {q with
      completeHistoryEarliestFirst := [.remittance {r with taxYearBegins := ⟨2023,1,1⟩},.discontinue year true]} = some false :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
