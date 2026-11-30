import TaxLaw.FederalRateYears
import TaxLaw.SaleEscrow
import TaxLaw.AbroadPartner

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Withheld
open California (Date)

inductive SellerStatement where
  | noClaim | residence | lastUse | exchange | conversion | lossOrNonrecognition | localCompany
  deriving Repr,ToJson,FromJson,DecidableEq

/-- One payment. Exchange cash relates only to funds not spent on qualifying
    replacement property. The certified election is for this taxable portion. -/
structure LandPayment where
  date : Date
  paymentDate : Date
  locatedHereInterest897c1Ai : Bool
  cashIncludingInterest : Nat
  interestAndDiscount : Nat
  otherPropertyFMV : Nat
  assumedOrContinuingDebt : Nat
  seller : Seller
  organizedHere : Bool
  secretaryQualified : Bool
  permanentStaffedOffice : Bool
  foreclosureOrDeedInLieu : Bool
  bankNonDeedTrustee : Bool
  statement : SellerStatement
  reliesGoodFaithSignedUnderPerjury : Bool
  writtenBuyerNotice : Bool
  deferredIntermediary : Bool
  installmentPrincipal : Option Nat
  exchangeDeadline : Option Date
  failedIdentificationOrReceipt : Bool
  taxableExchangeCash : Nat
  election : Choice593
  prescribedWrittenPerjuryForm : Bool
  someoneResponsibleForClosing : Bool
  thisPersonCloses : Bool
  receivesAndDisburses : Bool
  assistedBeyondNotice : Bool
  chargedDollars : Nat
  ftbRequestsSupport : Bool
  deriving Repr,ToJson,FromJson

def corporateSeller (s : Seller) := s != .individual && s != .trust && s != .partnership
def permanentPlace (x : LandPayment) := x.organizedHere || x.secretaryQualified || x.permanentStaffedOffice
def entitySeller (x : LandPayment) := corporateSeller x.seller || x.seller == .partnership
def priceOfLand (x : LandPayment) :=
  x.cashIncludingInterest - x.interestAndDiscount + x.otherPropertyFMV + x.assumedOrContinuingDebt
def signedLandClaim (x : LandPayment) := x.reliesGoodFaithSignedUnderPerjury && x.statement != .noClaim &&
  (x.statement != .localCompany || corporateSeller x.seller)
def signedExchange (x : LandPayment) := signedLandClaim x && x.statement == .exchange

def fixedLandTerms (x : LandPayment) : Property :=
  ⟨priceOfLand x,x.locatedHereInterest897c1Ai,x.seller,permanentPlace x,
   x.foreclosureOrDeedInLieu || x.bankNonDeedTrustee,
   signedLandClaim x && (!signedExchange x || (!x.failedIdentificationOrReceipt && x.taxableExchangeCash==0)),
   x.writtenBuyerNotice,x.deferredIntermediary,x.election⟩

def portionOfPrice (x : LandPayment) :=
  if signedExchange x then x.taxableExchangeCash else x.installmentPrincipal.getD (priceOfLand x)

def soundLandPrice (x : LandPayment) :=
  x.date.valid && x.paymentDate.valid && x.date.stamp≤x.paymentDate.stamp &&
  x.cashIncludingInterest≥x.interestAndDiscount && portionOfPrice x≤priceOfLand x &&
  !(x.installmentPrincipal.isSome && signedExchange x) &&
  (!signedExchange x || !x.failedIdentificationOrReceipt || x.exchangeDeadline.any
    (fun y => y.valid && y.stamp≥x.date.stamp))

def selectedPayment (x : LandPayment) : Option Nat :=
  if !soundLandPrice x || x.date.year<2022 then none
  else if !subject593 (fixedLandTerms x) || !(x.writtenBuyerNotice || x.deferredIntermediary) then some 0
  else
    let n := portionOfPrice x
    match x.election with
    | .statutoryThird => some (saleFraction n)
    | .formDecimal => some (cents n 333)
    | .alternative .. => if x.prescribedWrittenPerjuryForm then select593 (fixedLandTerms x) else none

def gainElection : Choice593 → Bool
  | .alternative .. => true
  | _ => false

def isEscrowCloser (x : LandPayment) :=
  if x.someoneResponsibleForClosing then x.thisPersonCloses else x.receivesAndDisburses
def permittedFee (x : LandPayment) := if x.assistedBeyondNotice then 45 else 0
def remitNextMonth (d : Date) : Date :=
  if d.month==12 then ⟨d.year+1,1,20⟩ else ⟨d.year,d.month+1,20⟩

def maxRealtyRate (a : Bool) (s : Seller) : EstimateLine := [clause a False (.rate (gainRate s) 10000)]

def landDeductions (x : LandPayment) : List EstimateLine :=
  let p := fixedLandTerms x
  let a := soundLandPrice x && x.date.year≥2022 && p.californiaInterest
  let ent := entitySeller x
  let corp := corporateSeller x.seller
  let applies := a && (!ent || !permanentPlace x)
  let req := a && subject593 p && (p.notifiedInWriting || p.facilitator)
  let answer := selectedPayment x
  let election := req && gainElection p.method
  let duty := req && answer.isSome
  let claim := fun k => a && signedLandClaim x && x.statement==k
  let exchange := claim .exchange
  let noticeDays := exchange && x.exchangeDeadline.any (·.valid)
  let escrow := a && isEscrowCloser x
  let installment := applies && x.installmentPrincipal.isSome
  let warning := "Form must warn of limits on escrow advice and encourage consulting a tax professional"
  [taxLine applies "Disposition by covered transferor" ++
     missingEstimate (p.californiaInterest && !a) "Check pre-2022 terms, price, payments and exchange dates",
   taxUnless a ent "Seller other than corporation or partnership",taxLine (a && corp) "Test corporate place",
   taxLine (a && x.seller==.partnership) "Test partnership place",
   taxLine (applies && ent) "No permanent California place following transfer",
   taxLine (a && ent && !x.organizedHere) "No local organization",
   taxLine (a && ent && !x.secretaryQualified) "Not qualified here",
   taxLine (a && ent && !x.permanentStaffedOffice) "No permanent staffed office",
   taxLine (duty && !election) "Selected, statutory one thirtieth, and printed .0333, in that order" ++
     installmentLine (duty && !election) (answer.getD 0) ++
     installmentLine (duty && !election) (saleFraction (portionOfPrice x)) ++
     installmentLine (duty && !election) (cents (portionOfPrice x) 333),
   installmentLine (duty && election) (answer.getD 0) ++
     missingEstimate (election && answer.isNone) "Validate executed election and gain floor",
   maxRealtyRate (election && !corp) x.seller,
   maxRealtyRate (election && (p.transferor==.s || p.transferor==.financialS)) x.seller,
   taxLine election "Use FTB certificate",taxLine election warning,
   taxLine a "FTB must provide printable form and online gain estimate",taxLine a warning,
   taxUnless applies (!req) "Withhold after exceptions",
   taxLine (a && p.fullPrice≤100000) "Price exception",taxUnless (a && !p.notifiedInWriting) p.facilitator "No duty absent notice",
   taxLine (a && x.foreclosureOrDeedInLieu) "Foreclosure exception",
   taxLine (a && x.bankNonDeedTrustee) "Bank trustee exception",
   taxLine (a && p.signedValidSellerExemption) "May rely on perjury certificate",
   taxLine (claim .residence) "Seller or decedent principal residence",
   taxLine (claim .lastUse) "Last use as seller residence",
   taxUnless exchange x.failedIdentificationOrReceipt "Exclude nonrecognized exchange portion",
   taxLine (exchange && x.failedIdentificationOrReceipt) "Review lost section 1031 protection",
   quarterDate noticeDays (California.Statute.plusDays 10 (x.exchangeDeadline.getD x.date)) ++
     baseLine exchange x.taxableExchangeCash ++ missingEstimate (exchange && !noticeDays) "Identify statutory period if deferred",
   taxLine exchange "FTB may regulate qualifying disbursements",
   taxLine exchange "FTB guidance exempt from Government Code chapter 3.5",
   taxLine (claim .conversion) "Involuntary conversion with qualifying replacement intent",
   taxLine (claim .lossOrNonrecognition) "Loss or nonrecognized gain",
   taxLine (claim .localCompany) "Corporation certifies permanent place",
   baseLine installment (portionOfPrice x),baseLine installment p.fullPrice,
   taxLine duty "Report and remit to FTB at prescribed time" ++
     quarterDate (duty && escrow && x.date.stamp == x.paymentDate.stamp) (remitNextMonth x.date) ++
     taxLine (duty && escrow && x.date.stamp == x.paymentDate.stamp) "Monthly consolidation permitted",
   taxLine (a && x.ftbRequestsSupport && (gainElection x.election || signedLandClaim x))
     "Send signed certificate and supporting documents",
   taxLine p.californiaInterest "California interest under section 897(c)(1)(A)(i)",
   taxLine escrow "Real estate escrow person",taxLine (escrow && x.someoneResponsibleForClosing) "Responsible closer",
   taxLine (escrow && !x.someoneResponsibleForClosing) "Fallback recipient and disburser",
   taxUnless escrow x.assistedBeyondNotice "Any fee unlawful",taxLine (escrow && x.assistedBeyondNotice)
     "Assistance includes clarification or requested remittance",taxLine (escrow && !x.assistedBeyondNotice)
     "Notice alone insufficient",
   baseLine escrow (permittedFee x) ++ taxLine (escrow && x.chargedDollars>permittedFee x) "Excess fee barred",
   baseLine a p.fullPrice,baseLine a (x.cashIncludingInterest-x.interestAndDiscount),baseLine a x.otherPropertyFMV,
   baseLine a x.assumedOrContinuingDebt,taxLine a "FTB may specify de minimis requirements"]

structure PeriodicCollection where
  listedItemUnderB : Bool
  controlsOrDelivers : Bool
  amountFTBRequiresCents : Option Nat
  unknownOwnerSecurityInterest : Bool
  ftbAuthorized : Bool
  californiaDirectorServicesForPayingCorporationByNonresident : Bool
  failedWithholdOrRemit : Bool
  deriving Repr,ToJson,FromJson

def stateWithholding (q : LandPayment × PeriodicCollection) : List EstimateLine :=
  let p := q.2
  let x := q.1
  let a := p.listedItemUnderB && p.controlsOrDelivers
  let d := p.californiaDirectorServicesForPayingCorporationByNonresident
  let t := a && p.amountFTBRequiresCents.isSome && !d
  let since := fun y => x.locatedHereInterest897c1Ai && x.date.valid && x.date.year≥y
  let legacy := fun y => x.locatedHereInterest897c1Ai && x.date.valid && x.paymentDate.valid &&
    x.installmentPrincipal.isSome && x.date.year<y && x.paymentDate.year≥y
  [taxUnless a d "FTB may require withholding and transmittal" ++ installmentLine t (p.amountFTBRequiresCents.getD 0),
   taxLine p.listedItemUnderB "Enumerated or other fixed or determinable income",
   taxLine (a && p.unknownOwnerSecurityInterest && p.ftbAuthorized) "May deduct from interest",
   taxLine (p.failedWithholdOrRemit && (t || (selectedPayment x).any (· > 0))) "Liability under section 18668"] ++
    landDeductions x ++
  [taxLine d "Director payment exempt from withholding",taxLine d "Payer must report",
   taxLine d "Return to FTB",taxLine d "Statement to director",
   taxLine (since 2003) "Apply 2002 amendments",taxLine (legacy 2003) "Earlier sale outside 2002 amendments",
   taxLine (since 2009) "Apply 2009 disposition rules",taxLine (legacy 2009) "Earlier sale outside 2009 rules",
   taxLine (since 2022) "Current disposition rules"]

def splitLandPayment (debt : Nat) : LandPayment :=
  ⟨⟨2025,6,10⟩,⟨2026,5,9⟩,true,90000,10000,0,debt,.individual,false,false,false,
   false,false,.noClaim,false,true,false,some 30000,none,false,0,.statutoryThird,false,
   true,true,true,false,20,false⟩

theorem one_dollar_above_land_price :
    selectedPayment (splitLandPayment 20000) = some 0 ∧
    selectedPayment (splitLandPayment 20001) = some 100000 ∧
    selectedPayment {splitLandPayment 20001 with election := .formDecimal} = some 99900 := by decide

theorem window_uses_total_price (q : LandPayment) (hPrice : priceOfLand q ≤ 100000)
    (ready : soundLandPrice q) (since : 2022 ≤ q.date.year) : selectedPayment q = some 0 := by
  simp [selectedPayment,ready,Nat.not_lt_of_ge since,subject593,fixedLandTerms,Nat.not_lt_of_ge hPrice]

end TaxLaw.IncomeDeductionsLaw
