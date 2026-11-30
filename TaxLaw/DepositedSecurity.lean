import TaxLaw.ReconsiderationOfExcise
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

inductive BondIssuer where
  | unitedStates | california | otherGovernment | privateIssuer
  deriving Repr, DecidableEq, ToJson, FromJson
inductive DepositAsset where
  | cash | insuredBankOrSavingsDeposit | otherCashEquivalent
  | bond (issuer : BondIssuer) (bearer : Bool)
  | suretyBond (admittedInsurer dulyExecuted payableToState allObligations faithfulPerformance : Bool)
  | other
  deriving Repr, DecidableEq, ToJson, FromJson
def qualifiedSurety : DepositAsset → Bool
  | .suretyBond admitted executed payable all faithful => admitted && executed && payable && all && faithful
  | _ => false
def governmentSecurity : DepositAsset → Bool
  | .bond issuer _ => issuer != .privateIssuer | _ => false
def trustSecurity (src : String) (a : DepositAsset) :=
  let liquid := a == .cash || a == .insuredBankOrSavingsDeposit
  if ["55022","6480.7"].contains src then false
  else if ["30141","32102"].contains src then liquid || qualifiedSurety a
  else liquid || (governmentSecurity a && !["7486","60401"].contains src)
def cessationCreditRule : String → Option String
  | "6701" => some "6815" | "38501" => some "38565" | "8951" => some "8956"
  | "7486" => some "7487" | "60401" => some "60406" | _ => none

inductive SaleOfDeposit where
  | publicAuction | otherPublicSale | privateSale
  deriving Repr, DecidableEq, ToJson, FromJson
structure DepositDisposal where
  holder : Agency
  heldForThisAccount : Bool
  asset : DepositAsset
  necessaryForRecovery : Bool
  taxFeeOrCollectionCents : Nat
  penaltyCents : Nat
  interestCents : Nat
  otherDueUnderPartCents : Nat
  otherPartsDueInThisDivisionCents : Nat
  prevailingMarketCents : Option Nat
  priceCents : Nat
  saleMethod : SaleOfDeposit
  saleDate : Date
  sold : Bool
  notice : Option AssessmentDelivery
  deriving Repr, ToJson, FromJson
def specifiedLeadTime (src : String) :=
  ["43102","45102","46401","50108.2","55022"].contains src
def agencyForSale (src : String) : Agency :=
  if ["6701","38501","8951","30243","43351","45352","46302","50120.2","55102"].contains src then
     .department else .board
def eligibleBearer (q : DepositDisposal) :=
  (q.asset == .bond .unitedStates true || q.asset == .bond .california true) &&
    q.prevailingMarketCents.any (fun quote => quote ≤ q.priceCents)
def depositDebt (q : DepositDisposal) :=
  q.taxFeeOrCollectionCents + q.penaltyCents + q.interestCents + q.otherDueUnderPartCents
def authorizesSaleMethod (src : String) (q : DepositDisposal) :=
  let anyPublic := ["8951","30243","32312","43351","45352","46302","50120.2","55102"].contains src
  let collectable := if anyPublic then depositDebt q
    else q.taxFeeOrCollectionCents + q.penaltyCents + (if src == "6480.7" then 0 else q.interestCents)
  let channel := match q.saleMethod with
    | .publicAuction => true
    | .otherPublicSale => anyPublic
    | .privateSale => ["38501","46401","6480.7"].contains src && eligibleBearer q
  channel && q.heldForThisAccount && q.necessaryForRecovery && collectable > 0
def depositSaleFirstDay (src route : String) (q : DepositDisposal) : Option Date := do
  let n ← q.notice
  guard (n.namesCorrectParty && n.issuer == q.holder && n.day.valid)
  if specifiedLeadTime src then
    match n.route with
    | .hand direct _ _ => guard direct; return California.Statute.plusDays 30 n.day
    | .post _ _ record _ _ => guard record; return California.Statute.plusDays 40 n.day
    | _ => none
  else if src == "6480.7" then
    match n.route with
    | .hand direct _ _ => guard direct; return n.day
    | .post .. => serviceDayBy route n
    | _ => none
  else serviceDayBy route n
def depositSurplus (src : String) (q : DepositDisposal) :=
  q.priceCents - (depositDebt q + (if src == "32312" then q.otherPartsDueInThisDivisionCents else 0))
def saleNoticeRequirement (src : String) (scope : Bool) (q : DepositDisposal) :=
  clause (scope && specifiedLeadTime src && q.heldForThisAccount && q.necessaryForRecovery) False
    (Effect.instruction "Serve the depositor personally or by mail to the address of record.")
def authorizationToSell (src : String) (actor : Agency) (scope : Bool) (q : DepositDisposal) :=
  let request := scope && q.holder == actor && authorizesSaleMethod src q
  [clause (request && q.saleMethod != .privateSale) False
     (Effect.instruction "Public sale authorized as necessary to recover the statutory debt, subject to notice requirements."),
   saleNoticeRequirement src (scope && src != "50108.2") q]
def disposalConsequences (src route : String) (actor : Agency) (scope : Bool) (q : DepositDisposal) :=
  let authorized := scope && q.holder == actor && authorizesSaleMethod src q
  let earliest := depositSaleFirstDay src route q
  let timely := q.saleDate.valid && earliest.any (fun first => first.stamp ≤ q.saleDate.stamp)
  let sold := scope && q.heldForThisAccount && q.sold
  [clause (authorized && q.saleMethod == .privateSale) False
      (Effect.instruction "U.S. or California bearer bond may be sold privately at the prevailing market price or higher."),
   saleNoticeRequirement src (scope && src == "50108.2") q,
   clause (authorized && specifiedLeadTime src) False
     (.instruction "Address mailed notice to the depositor at the address of record. Allow at least 30 days for personal service or 40 days by mail."),
   clause (authorized && !specifiedLeadTime src) False
     (.instruction (if src == "6480.7" then
       "Serve personally or by mail. Use deficiency service and the address of record for mail."
       else "Apply the prescribed service rules for deficiency notices under §" ++ route ++ ".")),
   clause (authorized && earliest.isSome) False (.deadline (earliest.getD q.saleDate)),
   clause (authorized && timely) False (.instruction "Sale notice satisfies the prescribed mode and period."),
   clause ((sold && !authorized) || (authorized && !timely)) False
      (.review "Check sale authority, mode, price and notice, including any private-sale exception."),
   clause sold False (.instruction "Return the surplus to the depositor."),
   clause sold False (.cents (depositSurplus src q))]

inductive ComplianceKind where
  | reportOrReturn | taxOrCollection | otherTaxOrFeeAdministeredByBoard
  deriving Repr, DecidableEq, ToJson, FromJson
structure DueRecord where
  kind : ComplianceKind
  due : Date
  fulfilled : Option Date
  deriving Repr, ToJson, FromJson
structure ComplianceHistory where
  first : Date
  throughExclusive : Date
  scheduleComplete : Bool
  records : List DueRecord
  deriving Repr, ToJson, FromJson
def dutiesTimely (k : ComplianceKind) (h : ComplianceHistory) :=
  h.scheduleComplete && h.first.valid && h.throughExclusive.valid &&
    (Procedure.months h.first 36).stamp ≤ h.throughExclusive.stamp &&
    h.records.all (fun x => x.kind != k || (x.due.valid &&
     (x.due.stamp < h.first.stamp || h.throughExclusive.stamp ≤ x.due.stamp ||
       x.fulfilled.any (fun paid => paid.valid && paid.stamp ≤ x.due.stamp))))
def threeTimelyYears : ComplianceHistory :=
  ⟨⟨2022,1,1⟩,⟨2025,1,1⟩,true,
   [⟨.reportOrReturn,⟨2024,10,31⟩,some ⟨2024,10,31⟩⟩,⟨.taxOrCollection,⟨2024,10,31⟩,some ⟨2024,10,30⟩⟩]⟩
def bondDisposalExample : DepositDisposal :=
  let n := {assessmentExample .feePayer with issuer := .board,day := ⟨2025,1,10⟩,route := .post true true true true true}
  ⟨.board,true,.bond .unitedStates true,true,40000,5000,80,0,400,some 54000,55000,
    .privateSale,⟨2025,2,19⟩,true,some n⟩
theorem bearer_bond_price_and_lead_time :
    let q := bondDisposalExample
    authorizesSaleMethod "46401" q ∧ !authorizesSaleMethod "43102" q ∧
    !authorizesSaleMethod "46401" {q with priceCents := 53999} ∧
    depositSaleFirstDay "46401" "46202" q = some ⟨2025,2,19⟩ ∧
    depositSurplus "46401" q = 9920 ∧ depositSurplus "32312" q = 9520 := by decide +kernel
end TaxLaw.StateProcedureLaw
