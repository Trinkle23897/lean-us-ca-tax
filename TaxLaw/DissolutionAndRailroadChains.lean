import TaxLaw.DefaultsOnFranchiseReturns

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open CompanyGroupLaw (Discontinued inactiveReturn dormantYear)
open CompanyLife (Railroad affiliated)

def abatedDebtRows (recapture : Bool) (x : Discontinued) : List Finding :=
  let p := dormantYear x
  let idled := p.statutoryDomesticCorporationOrLLC && p.neverActiveOrPriorReturnsComplete
  let q := inactiveReturn x
  let remitted := q.boardMayRemit && x.boardGrants
  let revoke := q.outsideDeficiencyProcedure
  if recapture then
    [shareIf revoke q.twiceImmediatelyDueWithAdditionalPenalty 2 ++
       shareIf revoke q.taxRemitted 2 ++ amountIf revoke p.accrued19101OnPenalty,
     instructionIf revoke "The additional penalty cumulates with other applicable penalties.",
     instructionIf revoke "Assess and collect the revived amounts and penalty outside deficiency procedures."]
  else
    [instructionIf q.boardMayRemit "FTB may grant requested abatement." ++
       amountIf remitted q.withPenaltiesAndInterest,
     instructionIf x.qualifyingDomesticForm "Test eligibility year by year.",
     instructionIf idled "Qualifying domestic legal form and activity history.",
     instructionIf (idled && !x.everActive23101a) "Never operated here.",
     instructionIf (idled && x.everActive23101a) "Prior returns complete.",
     amountIf idled (p.qualifiedTax+p.eligibleInterestAndPenaltiesIncluding19141) ++
       amountIf idled q.excludedClaims,
     amountIf remitted q.taxRemitted,
     instructionIf (idled && x.noAssetsAndAllOperationsCeasedAtRequest)
       "All operations ceased and no assets remained at request.",
     instructionIf (idled && x.dissolvedOrCanceledAtSecretaryBeforeGrant)
       "Dissolution or cancellation completed before abatement.",
     instructionIf true "FTB may prescribe implementing regulations.",
     instructionIf true "Government Code Chapter 3.5 excludes the listed FTB issuances."]

def railChainRows (x : Railroad) : List Finding :=
  let yes := affiliated x
  let windows := x.day16OfMonthAfterClose :: x.periodsOfIncome
  let each := !x.periodsOfIncome.isEmpty && windows.all (fun xs => !xs.isEmpty)
  let own := windows.all (fun xs => xs.all (fun c => c.eligibleStock>0 &&
    c.groupOwnedDirectly≤c.eligibleStock && 5*c.groupOwnedDirectly≥4*c.eligibleStock))
  let parent := windows.all (fun xs => xs.any (fun c => c.eligibleStock>0 &&
    c.parentOwnedDirectly≤c.groupOwnedDirectly && 5*c.parentOwnedDirectly≥4*c.eligibleStock))
  let business := windows.all (fun xs => xs.all (fun c => c.railOrRentsForRail || c.holdsRailNoOtherTrade))
  [instructionIf yes "Affiliated railroad group throughout realization and on day 16 of the following month.",
   ratioIf (each && own) 80 100,ratioIf (each && parent) 80 100,
   instructionIf (each && business) "Every nonparent is a carrier or qualifying holding corporation. Include rail rents.",
   instructionIf yes "Chapter 17 apportionment authority continues.",
   instructionIf each "Remove nonvoting dividend-limited preferred stock for ownership tests only."]

theorem abatement_penalty_on_tax_alone :
    let p := inactiveReturn (CompanyGroupLaw.discoveredAssets true)
    p.withPenaltiesAndInterest = 870 ∧ p.excludedClaims = 1200 ∧
      p.twiceImmediatelyDueWithAdditionalPenalty = 2*(870+400+20) :=
  by decide +kernel

theorem day_sixteen_strict_control :
    affiliated (CompanyGroupLaw.railSample 80 false).facts = true ∧
    affiliated (CompanyGroupLaw.railSample 79 false).facts = false :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
