import TaxLaw.HousingFundsAndCompliance

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open FinancingLaw

def housingAffiliateRows (x : OwnerCreditYear) : List Finding :=
  let choice := x.assignment
  let assigned := choice.bind affiliateShare
  let yes := assigned.isSome
  [optionalAmount (assigned.map Prod.snd) ++
     reviewIf (choice.isSome && !yes) "Check 100% voting common stock affiliation under 1993 law at year end.",
   instructionIf yes "Annual election.",instructionIf yes "Original recipient chooses method.",
   instructionIf yes "Irrevocable for current year.",
   instructionIf (yes && choice.any (·.changingForLaterYear)) "Show later changes on each affected return."]

def saleAndTransitionRows (next corp : Bool) (x : OwnerCreditYear) : List Finding :=
  let used := tenantCreditUse next corp x
  let yr := x.pending.taxYear
  let v := housingSaleEffect x
  let change := transition1990 x.commencement
  let offered := x.sale.isSome
  let sold := v.any (·.committeeAnnualListing)
  let check := instructionIf true
  let carry := optionalAmount (used.map Prod.snd)
  let continued := instructionIf x.federal42InForce "Continues from December 1, 1990 while §42 remains in force."
  let amend := instructionIf (yr ≥ 1994 || (corp && yr == 1993 && x.assignment.isSome))
    "Apply Chapter 1222 of the Statutes of 1993."
  List.flatten [
    [check "Apply modified §42(l) certification and reporting.",
   check "Report to FTB in place of Secretary.",
   optionalAmount (used.map Prod.fst) ++ carry ++ reviewIf used.isNone "Check ownership, assignment and sale against gross award before applying available tax.",
   instructionIf change.1 "1989 federal allocation qualifies for state 1990 transition.",
   countIf change.1 x.commencement.firstPlacedYear,
   instructionIf change.2.1 "Apply prior law to extent of conflict.",
   instructionIf change.1 "Application must meet allocation threshold and preferences.",
   instructionIf (!change.2.2) "Credit period cannot begin before 1990.",
   instructionIf (yr > 1989) "Apply PL 101-508 §11407(a) extension.",
   check "No §11407(c) acceleration."],
    if corp then housingAffiliateRows x else [],
    [instructionIf (v.any (·.saleAuthorized)) "Election valid before final allocation." ++ instructionIf (v.any (·.oldLawRevocationAvailable)) "One revocation before final award." ++ reviewIf (offered && !v.any (·.saleAuthorized)) "Check election rules at application and closing.",
   shareIf offered (4*((x.sale.map (·.offered)).getD 0)) 5,
   instructionIf sold "Within 10 days, report buyers, TINs, face and consideration to CTCAC." ++ reviewIf (sold && !v.any (·.sellerTimelyAndComplete)) "Check delinquent or incomplete report.",
   instructionIf sold "Annual CTCAC listing to FTB.",
   instructionIf offered "Multiple unrelated buyers permitted.",
   optionalAmount (v.map (·.soldWithSellerOnlyLiabilityAndBuyerUse)) ++ instructionIf sold "Only seller bears obligations. Buyer may use as original recipient.",
   instructionIf (x.sale.any (·.allowedOnAnySellersReturn)) "Deny sale of previously allowed credit.",
   check "CTCAC may issue exempt implementing guidance."],
    if corp then [carry,continued,amend] else [amend,continued ++ carry]
  ]

def affordableHousingPlanRows (next corp : Bool) (x : OwnerCreditYear) : List Finding :=
  List.flatten [housingSponsorRows next corp x,housingRatesRows next x,convertedProjectRows next x,
    sponsorCashAndLimits next x,housingProgramRows x,housingRemediesAndPriorities corp x,
    saleAndTransitionRows next corp x]

def saleAndAssignment (assigned : Nat) : OwnerCreditYear :=
  let owner := ownerClaimInCalifornia false true
  let trade := {tradeExample 24000 with
    electedInApplication := true, offered := 30000, transactionComplete := true, daysUntilCompleteReport? := some 7}
  {owner with
    sale := some trade, assignment := some ⟨34255,assigned,true,false,false,true⟩}

theorem certified_credit_traces_federal_financing :
    localAccess false (exampleRoute true) = some false ∧
    localAccess true (exampleRoute true) = some true ∧
    issuedHousingCredit false true (ownerClaimInCalifornia false true) = some 34255 ∧
    issuedHousingCredit true true (ownerClaimInCalifornia true true) = some 34000 := by decide +kernel

theorem transferred_credit_used_once :
    retainedHousingCredit false true (saleAndAssignment 4255) = some 0 ∧
    retainedHousingCredit false true (saleAndAssignment 4256) = none ∧
    tenantCreditUse false true (saleAndAssignment 4255) = some (5000,0) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
