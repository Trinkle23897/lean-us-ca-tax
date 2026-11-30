import TaxLaw.DigitalBuyerPayment
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive PaymentEffect where
  | instruction (rule : String)
  | review (question : String)
  | cents (amount : Nat)
  | deadline (date : Date)
  | firstUsePlaces (places : List BusinessPlace)
  | indexedPeriod (firstYear lastYear : Nat)
  deriving Repr, DecidableEq, ToJson
def paymentRow (active : Bool) (rule : String) : List (Norm PaymentEffect) :=
  [clause active False (.instruction rule)]
def adjustmentDate (year : Nat) : Date :=
  let next := 2031 + 5 * ((year-2031+4)/5)
  ⟨next,10,1⟩
def digitalShiftRows (key : String) (sales : Bool) (q : DigitalDeal) : Plan PaymentEffect :=
  let p := digitalInputs q sales
  let now := GoodsLaw.inEdition true q.sale.date
  let covered := now && p.remoteOrElectronic
  let who := digitalParty sales q
  let buyer := who == .buyerSelfAssessWithPermit
  let waived := who == .retailerAfterWaiver
  let coveredPair := covered && !q.account.insurerArticleXIII28 && completeDigitalDates q
  let above := digitalExceeded sales q
  let applicant := above && submitsDigitalWaiver q
  let index := q.account.index.bind calculatedDigitalCents
  let y := (q.account.index.map (·.computedOn.year)).getD 0
  let duty := if sales then "Retailer relieved of sales tax despite ordinary §6010.5 situs."
      else "Retailer relieved of collecting use tax despite ordinary §6010.5 situs."
  ⟨key,[
    [clause above (¬buyer) (.instruction duty),
     clause (covered && q.account.insurerArticleXIII28) False (.instruction
       (if sales then "Insurer excluded under §6052(a)." else
         "Regulation 1567(b) exempts storage, use and consumption by insurance companies.")),
     clause (covered && who == .requireReview) False
       (.review "Check ledger dates, applicable indexed threshold and the waiver's approval and locations.")],
    [clause coveredPair False (.cents p.currentOnePairIncludingTransactionCents),
     clause (coveredPair && p.year ≥ 2028) False (.cents p.priorOnePairCents),
     clause (coveredPair && (SalesAct.threshold p).isSome) False
       (.cents ((SalesAct.threshold p).getD 0)),
     clause above False (.instruction "The same retailer–purchaser pair exceeded the applicable annual limit.")],
    paymentRow (buyer && digitalCrossing sales q)
      "The entire transaction crossing the limit is subject to purchaser use-tax reporting.",
    [clause now False (.deadline (adjustmentDate p.year)),
     clause (now && index.isSome) False (.cents (index.getD 0)),
     clause (now && q.account.index.isSome && index.isNone) False
       (.review "Verify the October 1, 2026 CPI-U base, increase and five-year calculation date.")],
    [clause (now && index.isSome) False (.indexedPeriod (y+1) (y+5))],
    paymentRow buyer
      "Self-assess and remit use taxes due under Parts 1, 1.5 and applicable 1.6 and 1.7 directly to CDTFA.",
    [clause (applicant && p.applicationIncludingLocations) False
       (.instruction "Department may waive direct payment if necessary for efficient administration."),
     clause waived False (.instruction (if sales then "Retailer liable for sales tax after waiver."
       else "Retailer must collect use tax after waiver."))],
    [clause applicant False (.instruction
       (if sales then "Also give the retailer all expected first-use places of business. Use these as sale sites."
        else "Also give the retailer all expected first-use places of business. Use these as use sites.")),
     clause waived False (.firstUsePlaces q.account.expectedFirstUses)],
    paymentRow buyer "Obtain a use tax direct payment permit under §7051.3.",
    paymentRow now "Operative January 1, 2027."]⟩

structure DigitalAssessment where
  salesTaxAtIssue : Bool
  deal : DigitalDeal
  deriving Repr, ToJson, FromJson
def installationRows (key : String) (x : DigitalAssessment) : Plan PaymentEffect :=
  let q := x.deal
  ⟨key,[paymentRow (directDigitalUseExcluded x.salesTaxAtIssue q)
      "Exclude retaining or exercising rights solely to install or deploy for subsequent use solely outside California from storage and use under §§6052 and 6201.55.",
    paymentRow (GoodsLaw.inEdition true q.sale.date) "Operative January 1, 2027."]⟩
def outsideDeployment : DigitalAssessment :=
  let q := digitalPairExample
  ⟨true,{q with account := {q.account with
    expectedFirstUses := [.elsewhere 5]
    onlyInstallationOrDeploymentForSoleUseOutside := true}}⟩
theorem buyer_use_and_waiver_sites :
    directDigitalUseExcluded true outsideDeployment.deal ∧
    claimAt (decidePlan (digitalShiftRows "6201.55" false waiverExample)) 7 1 =
      some (.enacted (.firstUsePlaces [.california 23])) ∧
    claimAt (decidePlan (digitalShiftRows "6052" true digitalPairExample)) 1 0 =
      some (.enacted (.cents 500000001)) := by decide +kernel
end TaxLaw.StateProcedureLaw
