import TaxLaw.ThirdPartyWithholdingNotices

namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
open HouseholdCreditsLaw (ServiceMethod)

inductive PaymentInterest where
  | independentServices | dividend | rent | royalty | residual | patent
  | mineralRight | otherNaturalRight | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive ContractSource where
  | writtenSales | writtenServices | oralSales | oralServices | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure LevyPaymentItem where
  amountCents : Nat
  due : Date
  belongsToDebtor : Bool
  inPossessionOrControlWhenServed : Bool
  becameDueLaterOnServiceDay : Bool
  interest : PaymentInterest
  periodic : Bool
  enforceableObligation : Bool
  contract : ContractSource
  otherPayment : Bool
  earnings706011 : Bool
  depositFunds9102 : Bool
  deriving Repr, ToJson, FromJson
def qualifyingPayment (p : LevyPaymentItem) :=
  p.belongsToDebtor && !p.earnings706011 && !p.depositFunds9102 &&
    (p.interest != .other || (p.periodic && p.enforceableObligation) || p.contract != .other || p.otherPayment)

structure HolderLevy where
  issuer : Agency
  served : Date
  received : Date
  method : ServiceMethod
  holder : FinancialHolder
  holderIsServiceSupplier : Bool
  debtorLiableUnderPart : Bool
  debtorIsTimberOwner : Bool
  controlsDebtorPropertyOrPayment : Bool
  office : ReceivingOffice
  statedDueCents : Option Nat
  consumerAmountStated : Bool
  withdrawn : Option Date
  paidInFullIncludingInterest : Option Date
  externalExpiry55205 : Option Date
  -- Distinct assets only. Opening deposits are credits or personal property
  -- when independently covered at service. They never recur as payments.
  openingOtherCreditsAndPersonalPropertyCents : Nat
  payment : LevyPaymentItem
  otherPayments : List LevyPaymentItem
  deriving Repr, ToJson, FromJson
def levyAuthority (src : String) : Agency :=
  if src == "7855" then .controller
  else if src == "32387" || src == "11452" then .board else .department
def financialLevy (src : String) (q : HolderLevy) :=
  q.holder != .nonfinancial && officeMatches q.office true false &&
    q.statedDueCents.isSome && (src != "32387" || q.consumerAmountStated)
def levyServed (src : String) (q : HolderLevy) :=
  q.served.valid && q.received.valid && q.served.stamp ≤ q.received.stamp &&
    q.issuer == levyAuthority src && q.debtorLiableUnderPart && q.controlsDebtorPropertyOrPayment &&
    (q.method != .electronic || (src != "7855" && src != "11452")) &&
    (q.holder == .nonfinancial || financialLevy src q) &&
    (src != "41123.5" || !q.holderIsServiceSupplier) &&
    (src != "38503" || q.debtorIsTimberOwner)
def perPaymentLevy (src : String) := ["11452","38503","6703"].contains src
def levyDates (q : HolderLevy) :=
  q.withdrawn.all Date.valid && q.paidInFullIncludingInterest.all Date.valid
def levyExpires (src : String) (q : HolderLevy) : Option Date := do
  guard (levyServed src q && levyDates q)
  let expiry ← if src == "55205" then q.externalExpiry55205 else some (Procedure.months q.received 12)
  guard expiry.valid
  return Procedure.earlier (Procedure.earlier expiry q.withdrawn) q.paidInFullIncludingInterest
def atService (src : String) (q : HolderLevy) :=
  levyServed src q && levyDates q &&
    q.withdrawn.all (fun d => q.served.stamp < d.stamp) &&
    q.paidInFullIncludingInterest.all (fun d => q.served.stamp < d.stamp) &&
    (src != "55205" || q.externalExpiry55205.all (fun d => d.valid && q.served.stamp < d.stamp))
def afterServicePayment (q : HolderLevy) (p : LevyPaymentItem) :=
  p.due.valid && (q.served.stamp < p.due.stamp ||
     (q.served == p.due && p.becameDueLaterOnServiceDay))
def beforeLevyExpires (q : HolderLevy) (last : Option Date) (p : LevyPaymentItem) :=
  afterServicePayment q p && last.any (fun d => p.due.stamp < d.stamp)
def openingValue (q : HolderLevy) :=
  (q.payment :: q.otherPayments).foldl (fun total p =>
    if qualifyingPayment p && p.inPossessionOrControlWhenServed then total+p.amountCents else total)
    q.openingOtherCreditsAndPersonalPropertyCents
def laterValue (q : HolderLevy) (last : Option Date) :=
  (q.payment :: q.otherPayments).foldl (fun total p =>
    if qualifyingPayment p && !p.inPossessionOrControlWhenServed && beforeLevyExpires q last p
    then total+p.amountCents else total) 0
def individualValue (q : HolderLevy) (last : Option Date) :=
  let p := q.payment
  let alreadyDue := p.inPossessionOrControlWhenServed && p.due.valid && p.due.stamp ≤ q.served.stamp
  if qualifyingPayment p && (alreadyDue || beforeLevyExpires q last p) then p.amountCents else 0
def aggregateWithheld (src : String) (q : HolderLevy) : Nat :=
  let last := levyExpires src q
  let base := if perPaymentLevy src then individualValue q last else openingValue q + laterValue q last
  if atService src q then min (q.statedDueCents.getD 0) base else 0

def recurringLevyRows (src : String) (q : HolderLevy) : Plan Effect :=
  let eligible := atService src q
  let last := levyExpires src q
  let per := perPaymentLevy src
  let p := q.payment
  let payment := eligible && qualifyingPayment p
  let due := q.statedDueCents.getD 0
  let initial := openingValue q
  let later := laterValue q last
  let authority := agencyName (levyAuthority src)
  let service := [
    clause eligible False (Effect.instruction ("Withhold and transmit to the " ++ authority ++ " at the designated time.")),
    clause (eligible && (!per || src == "6703")) False
      (.instruction (if per then "Notice has the effect of levy under a writ of execution."
                     else "Notice has writ-of-execution effect subject to the continuing levy rule.")),
    clause (src == "41123.5" && q.holderIsServiceSupplier) False (.instruction "Service supplier excluded as third-party holder."),
    clause (levyServed src q && (!levyDates q || q.statedDueCents.isNone ||
       (src == "55205" && q.externalExpiry55205.any (fun d => !d.valid)))) False
      (.review "Verify the notice amount, expiration, withdrawal and payment dates.")]
  let duration := if src == "55205" then [] else [[
    clause eligible False (Effect.instruction "Stop at full payment with accrued interest, withdrawal or the first anniversary of receipt, whichever is earliest."),
    clause (eligible && last.isSome) False (.deadline (last.getD q.received))]]
  let amount := [
    clause (eligible && q.statedDueCents.isSome) False (Effect.cents (aggregateWithheld src q)),
    clause (eligible && src == "55205" && last.isNone && initial < due) False
       (.review "This amount covers assets at service. Verify expiry before adding later payments under §55205."),
    clause (eligible && (if per then !p.due.valid else
       (p :: q.otherPayments).any (fun v => qualifyingPayment v && !v.inPossessionOrControlWhenServed && !v.due.valid))) False
       (.review "Verify payment dates to complete the amount.") ]
  let demand := [clause (eligible && q.statedDueCents.isSome) False (Effect.cents due)]
  let available := if per then [[clause eligible False (Effect.cents (individualValue q last))]]
    else [[clause eligible False (.cents (initial + later))],
          [clause eligible False (.cents initial)],
          [clause (eligible && last.isSome) False (.cents later)]]
  let definitions := [[
    clause (eligible && (p.earnings706011 || p.depositFunds9102)) False
       (Effect.instruction "Exclude earnings and deposit account funds from recurring payments."),
    clause (eligible && src == "11452" && p.earnings706011) False
       (.review "Verify §11452's printed CCP §706.001(a) reference against the §706.011(a) earnings definition.")],
    directRow (payment && p.interest != .other) "Include independent services, dividend, rent, royalty, residual, patent or natural rights payments.",
    directRow (payment && p.periodic && p.enforceableObligation) "Include periodic payments or credits under an enforceable obligation.",
    directRow (payment && p.contract != .other) "Include written or oral sales or service contract payments regardless of their label."]
  let finance := [
    clause (q.holder != .nonfinancial && !financialLevy src q) False
      (Effect.review "Verify the statutory debtor, amount and holding or designated office."),
    clause (financialLevy src q) False (.instruction "Amount and financial office requirements satisfied.")]
  ⟨src,[service] ++ duration ++ [amount,demand] ++ available ++ definitions ++ [finance]⟩

def recurringRent (d : Date) : LevyPaymentItem :=
  ⟨100,d,true,false,false,.rent,true,true,.other,false,false,false⟩
def continuingExample : HolderLevy :=
  ⟨.department,⟨2025,1,2⟩,⟨2025,1,6⟩,.electronic,.bank,false,true,true,true,⟨"A","A","B",none⟩,
    some 600,true,none,none,none,50,recurringRent ⟨2025,1,3⟩,
    [recurringRent ⟨2026,1,5⟩,recurringRent ⟨2026,1,6⟩,
     {recurringRent ⟨2025,2,3⟩ with earnings706011 := true},
     {recurringRent ⟨2025,3,3⟩ with depositFunds9102 := true}]⟩
theorem payment_between_service_and_receipt :
    aggregateWithheld "30315" continuingExample = 250 ∧
    aggregateWithheld "6703" continuingExample = 100 ∧
    aggregateWithheld "55205" continuingExample = 50 ∧
    aggregateWithheld "55205" {continuingExample with externalExpiry55205 := some ⟨2026,1,5⟩} = 150 ∧
    aggregateWithheld "41123.5" {continuingExample with holderIsServiceSupplier := true} = 0 := by decide +kernel
theorem cap_by_levy_notice (src : String) (q : HolderLevy) :
    aggregateWithheld src q ≤ q.statedDueCents.getD 0 := by
  unfold aggregateWithheld
  dsimp only
  split <;> omega
end TaxLaw.StateProcedureLaw
