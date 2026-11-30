import TaxLaw.ReleaseClocks
import TaxLaw.AdministrativeRefundAppeals
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

structure IncomePaymentSite where
  part : Nat
  fixedReturnDate : Date
  fixedReturnPlace : String
  filingExtension : Option Date
  article2Payment : Bool
  closures : Option (List Date)
  deriving Repr, ToJson, FromJson
def incomePaymentSiteRows (src : String) (q : IncomePaymentSite) : Plan Effect :=
  let tax := q.part == 10 || q.part == 11
  let d := withClosures q.fixedReturnDate q.closures
  ⟨src,[[clause tax q.article2Payment (.instruction "Pay at the same time and place as the return ignoring filing extensions."),
    clause (tax && d.isSome) q.article2Payment (.deadline (d.getD q.fixedReturnDate)),
    clause (tax && q.fixedReturnPlace != "") q.article2Payment (.instruction q.fixedReturnPlace),
    clause (tax && (d.isNone || q.fixedReturnPlace == "")) q.article2Payment
      (.review "Check the unextended return date, prescribed filing place and closures.")]]⟩
theorem filing_extension_does_not_move_payment (src : String) (q : IncomePaymentSite) (extended : Date) :
    incomePaymentSiteRows src {q with filingExtension := some extended} = incomePaymentSiteRows src q := rfl

inductive TrustCollectorKind where
  | corporation | partnership | limitedLiabilityCompany | trust | individualOrOther
  deriving Repr, DecidableEq, ToJson, FromJson
inductive CollectorRole where
  | taxpayer | officer | partner | manager | member | trustee | employee | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive CollectorDefault where
  | collection | truthfulAccounting | paymentOver | deposit | payment | taxReturn
  deriving Repr, ToJson, FromJson
inductive CollectorService where
  | inHand | registeredMail | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure TrustAccountNotice where
  mustCollectAccountAndRemit : Bool
  kind : TrustCollectorKind
  failuresAsToTimeOrManner : List CollectorDefault
  noticeOfFailure : Option Date
  how : CollectorService
  recipientAtEntity : CollectorRole
  part : Nat
  collectible : Date
  afterNoticeSameDay : Bool
  collected : Option Date
  amountCents : Nat
  bankHolidays : List Date
  deposited : Option Date
  depositedCents : Nat
  separateCaliforniaBankAccount : Bool
  designatedTrustForFTBPayableByCollectorAsTrustee : Bool
  keptUntilPaidOver : Bool
  ftbSatisfiedFutureCompliance : Bool
  effectiveCancellationSpecified : Option Date
  beforeCancellationSameDay : Bool
  deriving Repr, ToJson, FromJson
def serviceOnPrincipal (x : TrustAccountNotice) :=
  x.kind != .individualOrOther && [.officer,.partner,.manager,.member,.trustee].contains x.recipientAtEntity
def notifiedCollector (x : TrustAccountNotice) :=
  x.mustCollectAccountAndRemit && !x.failuresAsToTimeOrManner.isEmpty &&
    x.noticeOfFailure.any Date.valid && (x.how == .inHand || x.how == .registeredMail) &&
    (serviceOnPrincipal x || x.recipientAtEntity == .taxpayer)
def cancellationDay (x : TrustAccountNotice) : Option Date := do
  guard (notifiedCollector x && x.ftbSatisfiedFutureCompliance)
  let received ← x.noticeOfFailure
  x.effectiveCancellationSpecified.filter (fun d => d.valid && received.stamp ≤ d.stamp)
def specialCollection (x : TrustAccountNotice) :=
  notifiedCollector x && (x.part == 10 || x.part == 11) && x.collectible.valid &&
    x.noticeOfFailure.any (fun d => d.stamp < x.collectible.stamp || (d == x.collectible && x.afterNoticeSameDay)) &&
    (cancellationDay x).all (fun d => x.collectible.stamp < d.stamp || (x.collectible == d && x.beforeCancellationSameDay))
def depositInTrustBy (x : TrustAccountNotice) : Option Date := do
  let d ← x.collected
  guard (specialCollection x && d.valid && x.bankHolidays.all Date.valid && x.collectible.stamp ≤ d.stamp)
  TraderRights.businessAfter d 2 x.bankHolidays
def trustDepositSatisfied (x : TrustAccountNotice) :=
  x.depositedCents ≥ x.amountCents && x.separateCaliforniaBankAccount &&
    x.designatedTrustForFTBPayableByCollectorAsTrustee && x.keptUntilPaidOver &&
    (depositInTrustBy x).any (fun last => x.deposited.any (fun d =>
      d.valid && x.collected.any (·.stamp ≤ d.stamp) && d.stamp ≤ last.stamp))
def segregationOfCollectionsRows (src : String) (x : TrustAccountNotice) : Plan Effect :=
  let required := x.mustCollectAccountAndRemit
  let notice := notifiedCollector x
  let due := depositInTrustBy x
  let cancelled := cancellationDay x
  ⟨src,[
    directRow required "Person or employer is required to collect, account for and pay over tax.",
    directRow (required && !x.failuresAsToTimeOrManner.isEmpty) "A failure of collection, truthful accounting, pay-over, deposits, payments or returns occurred under the prescribed time or manner.",
    directRow notice "Notice of failure was delivered in hand or by registered mail.",
    [clause notice False (.instruction "Apply the special collection requirements."),
     clause (notice && serviceOnPrincipal x) False (.instruction "Service suffices for the entity and all its officers, partners, managers, members, trustees and employees.")],
    [clause (specialCollection x) False (.instruction "Collect the tax. Deposit and retain it until remittance in a separate California bank account designated in trust for FTB, payable by the collector as trustee."),
     clause due.isSome False (.deadline (due.getD x.collectible)),
     clause due.isSome False (.cents x.amountCents),
     clause (trustDepositSatisfied x) False (.instruction "Second banking day deposit, account designation and retention conditions met."),
     clause (specialCollection x && x.collected.isSome && due.isNone) False (.review "Confirm collection date and banking calendar.")],
    [clause (notice && x.ftbSatisfiedFutureCompliance) False (.instruction "FTB may cancel effective at the specified time."),
     clause cancelled.isSome False (.deadline (cancelled.getD x.collectible))]]⟩
def statutoryIncomePayment : IncomePaymentSite :=
  ⟨10,⟨2026,4,15⟩,"Franchise Tax Board",some ⟨2026,10,15⟩,false,none⟩
def collectorTrustExample : TrustAccountNotice :=
  ⟨true,.limitedLiabilityCompany,[.deposit],some ⟨2025,7,2⟩,.registeredMail,.member,10,⟨2025,7,3⟩,false,
    some ⟨2025,7,3⟩,170000,[⟨2025,7,4⟩],some ⟨2025,7,8⟩,170000,true,true,true,true,some ⟨2025,7,30⟩,false⟩
theorem collector_banking_period_and_cancellation :
    let q := collectorTrustExample
    depositInTrustBy q = some ⟨2025,7,8⟩ ∧ trustDepositSatisfied q ∧
    ¬trustDepositSatisfied {q with depositedCents := 169999} ∧
    ¬notifiedCollector {q with recipientAtEntity := .employee} ∧
    ¬specialCollection {q with collectible := ⟨2025,7,30⟩} := by decide +kernel
end TaxLaw.StateProcedureLaw
