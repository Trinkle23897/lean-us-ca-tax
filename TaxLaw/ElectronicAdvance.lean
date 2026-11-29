import TaxLaw.DealerPenalty
namespace TaxLaw.Merchants
open SourceReading Procedure Lean
structure Profile where
  year : Nat
  avgTaxDuePerMonthCents : Nat
  voluntaryUseCollector : Bool
  electionApproved : Bool
  licensedDivision10 : Bool
  departmentFindsOtherMethodNecessary : Bool
  deriving ToJson, FromJson, Repr
def mandatory (q : Profile) :=
  q.avgTaxDuePerMonthCents ≥ 1000000 && !q.voluntaryUseCollector &&
    !(q.year ≥ 2022 && q.licensedDivision10 && q.departmentFindsOtherMethodNecessary)
def methodProtected (q : Profile) := q.year == 2022 && q.licensedDivision10
inductive Channel where
  | paper
  | achStateDebit
  | achPersonCredit
  | fedwire (goodCause approved : Bool)
  deriving Repr, DecidableEq, ToJson, FromJson
def validChannel : Channel → Bool
  | .paper => false | .fedwire cause approved => cause && approved | _ => true
def transfer : Article "CA:6479.5" :=
  ⟨onFacts (fun c : Channel => (validChannel c,
    match c with
    | .paper => "outside"
    | .achStateDebit => "State pays banking costs"
    | .achPersonCredit => "Originator pays costs charged to state"
    | .fedwire _ _ => "Originator pays charges to both"))⟩
structure BankDay where
  initiated : Date
  nextBankingDay : Date
  settled : Date
  deriving ToJson, FromJson, Repr
def deemed (q : BankDay) :=
  if q.settled.stamp ≤ q.nextBankingDay.stamp then q.initiated else q.settled
structure PaymentLaw where
  who : Profile
  transferUsed : Option BankDay
  errors : ReturnError
  advance : Nat
  amountLatePenalty : Nat
  advanceWrongMethod : Nat
def eftResult (q : PaymentLaw) :=
  let eft := mandatory q.who || q.who.electionApproved
  let methodPenalty := mandatory q.who && !methodProtected q.who
  (mandatory q.who,q.transferUsed.map deemed,eft,
    if eft then some (extra {q.errors with
      underEFTArticle := true
      wrongMethodCents := if methodPenalty then q.errors.wrongMethodCents else 0}) else none,
    onAdvance q.advance q.amountLatePenalty (if methodPenalty then q.advanceWrongMethod else 0))
def requireEFT : Article "CA:6479.3" := ⟨onFacts eftResult⟩
def wrongChannelRelief : Article "CA:6479.4" :=
  ⟨direct (fun p : Bool × Cause => p.1) (fun p => excused p.2)⟩
structure ElectronicDocument where
  prescribedAuthentication : Bool
  otherwiseNeedsSignature : Bool
  filedByTaxpayerInRequiredForm : Bool
  returnDue : Option Date
  transmissionComplete : Date
def original : Article "CA:6479.31" := ⟨onFacts (fun d : ElectronicDocument =>
  (d.prescribedAuthentication,d.otherwiseNeedsSignature && d.filedByTaxpayerInRequiredForm,
    d.returnDue.map fun x => decide (d.transmissionComplete.stamp ≤ x.stamp)))⟩
theorem cutoff (b : BankDay) (due : Date)
    (onTime : b.initiated.stamp ≤ due.stamp) (afterDue : due.stamp < b.settled.stamp) :
    (deemed b).stamp ≤ due.stamp ↔ b.settled.stamp ≤ b.nextBankingDay.stamp := by
  unfold deemed; split <;> omega
end TaxLaw.Merchants
