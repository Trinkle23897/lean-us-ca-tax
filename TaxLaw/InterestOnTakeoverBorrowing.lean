import TaxLaw.CorporateLossDenials

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open CompanyGroupLaw

/-- Final adjusted financial amounts refer to the jurisdiction being
    tested. A FinanceBalance, when supplied, explains one bank's input.
    Other interest already reflects the applicable issue-date window.
    TestYear's original-issue field signifies non-date eligibility here. -/
structure AcquisitionBorrowing where
  year : AcquisitionInterest
  originalIncurrence : California.Date
  subordinationExplicitUnsecured : Bool := false
  optionInUnit : Bool := false
  refinancing : Bool := false
  affiliated : Bool := false
  lenderBalance : Option FinanceBalance := none
  deriving Repr, ToJson, FromJson

def selectBorrowing (ca : Bool) (x : AcquisitionBorrowing) : AcquisitionInterest :=
  let b := x.year.thisDebt
  let date := x.originalIncurrence.stamp
  let live := if ca then date>19701231 else date>19691009
  { x.year with
    thisDebt := {b with
      originalIssueForOtherwiseEligiblePurchaseAfter1970 := b.originalIssueForOtherwiseEligiblePurchaseAfter1970 && live}
    unclassifiedInterestOnThisWouldMeetA2 := x.year.unclassifiedInterestOnThisWouldMeetA2 &&
      financing b.acquisition && (!ca || date>19671231) }

def borrowingNow (ca : Bool) (x : AcquisitionBorrowing) : Option Bool := do
  let book := selectBorrowing ca x
  let b := book.thisDebt
  if !x.originalIncurrence.valid || !positionsOK b then return ← none
  if !properHoldings ca b.acquisition then return false
  (testAtClose ca b).map (·.1)

def lostTakeoverInterest (ca : Bool) (x : AcquisitionBorrowing) :=
  (borrowingNow ca x).map (groupInterest (selectBorrowing ca x))

def acquisitionInterestRows (ca : Bool) (x : AcquisitionBorrowing) : List Finding :=
  let book := selectBorrowing ca x
  let b := book.thisDebt
  let d := b.tests
  let result := testAtClose ca b
  let hit := borrowingNow ca x
  let known := hit.isSome
  let subject := hit.getD false
  let initial := b.carriedFromLastYear == .unclassified
  let stock := b.acquisition matches .stock ..
  let subordinated := b.subordinatedToTradeClaimsOrSubstantialUnsecuredDebt
  let option := b.convertibleIntoIssuerOrAccompaniedByOption
  let both := d.controlOrSubstantiallyAllProperty
  let fails := failsDebtTest d
  let lender := x.lenderBalance.any (·.bankOrPrincipallyLoansOrPurchasedDiscountedReceivables)
  let adjusted := x.lenderBalance.bind lenderAssets
  let average := "Divide by three. Apply agency rules for a partial year or shorter existence."
  let ins := instructionIf
  [optionalAmount (lostTakeoverInterest ca x) ++ reviewIf (lostTakeoverInterest ca x).isNone "Verify acquisition, ownership, prior retest and group totals.",
   amountIf known (5000000-reducingInterest book subject),
   amountIf known (reducingInterest book subject),
   ins (known && subject) "Corporate acquisition indebtedness.",
   ins (financing b.acquisition) "Provides acquisition consideration.",
   ins (stock && financing b.acquisition) "Stock.",
   ins (!stock && financing b.acquisition) "Plan covers two-thirds or more by noncash business asset value.",
   ins subordinated "Subordinated debt.",
   ins (subordinated && !x.subordinationExplicitUnsecured) "Subordinate to trade creditors generally.",
   ins (subordinated && x.subordinationExplicitUnsecured) "Express subordination to substantial unsecured debt.",
   ins option "Equity-linked debt.",
   ins (option && !x.optionInUnit) "Directly or indirectly convertible into issuer stock.",
   ins (option && x.optionInUnit) "Investment unit or arrangement with an option to acquire issuer stock.",
   ins fails "One or both financial tests met.",
   ins (3*d.indebtedness>2*d.moneyAndAdjustedAssetBasis) "Debt over twice equity.",
   ins (threeProfits d≤9*(currentInterest d:Int)) "Annual projected earnings no more than three times annual interest.",
   ins true "Use testing-date and adjusted financial definitions.",
   ins b.issueYearOfAnyQualifyingDebtForThisTarget "Test at year end for any applicable acquisition issuance for this target.",
   amountIf true d.indebtedness ++ balanceIf true ((d.moneyAndAdjustedAssetBasis:Int)-d.indebtedness),
   balanceIf true (threeProfits d) ++ ins true "Three-year adjusted profits before annual averaging.",
   balanceIf (!both) d.issuerAdjustedProfitsThreeYears,
   balanceIf both (threeProfits d) ++ ins both (if ca then "§24564 control or substantially all property." else "§368(c) control or substantially all property."),
   ins true "Earnings and profits for the three years ending on the testing date.",
   ins true "Add back interest.",
   ins true "Add back depreciation and amortization.",
   ins true (if ca then "Add back Part 11 tax." else "Add back chapter 1 tax."),
   ins true "Add back §301(c)(1) distributions except target-to-issuer." ++ ins ca average] ++ (if ca then [] else [ins true average]) ++
  [amountIf true (currentInterest d),
   amountIf (!both) d.issuerAnnualInterest,
   amountIf both (currentInterest d),
   ins lender "Apply adjustments to each bank or primary finance company.",
   optionalAmount (adjusted.map (·.1)) ++ optionalAmount (adjusted.map (·.2.1)),
   shareIf adjusted.isSome ((adjusted.map (·.2.2.1)).getD 0) ((adjusted.map (·.2.2.2)).getD 1),
   ins lender "Subtract the three years' proportional interest reductions from earnings and profits.",
   ins lender "Loans or purchase or discount of receivables, notes or installment obligations.",
   ins true "Apply continuation and release rules.",
   ins (initial && !subject) "No disallowance before first classification.",
   ins (!initial && subject) "Continue prior classification.",
   ins (isFirstCombined b && !fails) "Release now and thereafter on first successful combined test.",
   ins (subject && result.any (fun t => t.2 == .released)) "After three consecutive clean years release next year.",
   ins stock (if ca then "State requires 5% of voting power." else "At some time before year close hold at least 5% of voting power.") ++ amountIf (stock && !properHoldings ca b.acquisition) 0,
   ins (stock && !financing b.acquisition) "Exclude controlled nonrecognition transactions unless target existed outside issuer control immediately before.",
   ins b.substantiallyForeignTargetThreeYearException "Exclude foreign target with substantially all foreign-source income for prior three years or shorter existence.",
   ins x.affiliated "Treat §1504 members except target as includible, ignoring exclusions. Test current affiliates, profits only during membership.",
   ins true "Apply original-date and assumption rules.",
   dateIf x.refinancing x.originalIncurrence,
   ins (subject && book.liableAsIssuerGuarantorEndorserIndemnitorOrByAssumption) "Also reaches assumption, guarantee, endorsement or indemnity.",
   ins true "Debt status under other provisions determined independently."] ++ (if ca then [ins (x.originalIncurrence.stamp>19701231) "Debt incurred after December 31, 1970."] else [])

def sharesFellTo499 : AcquisitionBorrowing :=
  let book := nearRelease (.issuerOnly 2)
  { year := {book with thisDebt := {book.thisDebt with acquisition := .stock false true 501 499}},
    originalIncurrence := ⟨2020,8,15⟩ }

theorem fewer_votes_different_limit :
    borrowingNow true sharesFellTo499 = some false ∧ borrowingNow false sharesFellTo499 = some true ∧
    lostTakeoverInterest true sharesFellTo499 = some 600000 ∧
    lostTakeoverInterest false sharesFellTo499 = some 1450000 ∧
    (testAtClose false sharesFellTo499.year.thisDebt).map (·.2) = some .released :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
