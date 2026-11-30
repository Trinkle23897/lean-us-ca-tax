import TaxLaw.BusinessJointBooks

namespace TaxLaw.BusinessCreditsLaw
open ReturnsAndCollectionLaw (resolve)
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

theorem cafe_corporation_liabilities :
    (fileBusinessReturn incorporatedCafe).map
      (fun v => [Int.ofNat v.business.deductionDisallowed,v.usTaxable,v.caTaxable,
        Int.ofNat v.business.used.specified,v.usNetTax,v.caNetTax,v.combinedNetTax]) =
      some [1577,92737,100000,1577,17898,8840,26738] := by decide +kernel

theorem s_business_changes_both_returns :
    ((fileBusinessReturn (ownerCafe 50000)).bind JointCreditResult.owner) =
       some ⟨190777,200000,false,18155,6943,43057,9300,some 0,some (8976,55)⟩ ∧
    (fileBusinessReturn (ownerCafe 0)).map
       (fun v => (v.usNetTax,v.caNetTax,v.combinedNetTax)) = some (28919,5055,33974) := by
  decide +kernel

theorem three_years_before_forward :
    (resolve (businessJointRule "US:39") batteryPlantLoss).map (fun r =>
        (r.caNetTax,r.business.accounts.map (fun a =>
          (a.thisYear.applied,a.usedInPast.map Allocation.absorbed,a.forward2026)))) =
       some (800,[(0,[20,20,20],some 30)]) ∧
    (resolve (businessJointRule "US:45R") batteryPlantLoss).isNone := by decide +kernel

theorem hiring_and_zone_on_one_company :
    let claim := EarnedCredit.employment (streetEmployer 28)
    (resolve (businessJointRule "US:1396") (oneCompany claim)).map (fun v =>
      (v.business.used.empowermentZone,v.business.used.specified,v.usTaxable,v.usNetTax,v.caNetTax)) =
        some (1800,2400,95360,15826,8840) ∧
    verifiedIssues ⟨[claim],[currentLot .c1396 500],[],true⟩ = none := by decide +kernel

theorem no_new_credit_matches_prior_api :
    let schedule := CreditSchedule.mk [] [] [] true
    (fileBusinessReturn (.owner Cases.shareholder false schedule)).map JointCreditResult.combinedNetTax =
      (TaxLaw.file Cases.shareholder).toOption.map (·.owner.netTax) ∧
    (fileBusinessReturn (.company Cases.company .standard schedule)).map JointCreditResult.combinedNetTax =
      (Corp.calculate Cases.company).toOption.map Corp.Both.netTax := by decide +kernel

def producerJuly : JointBusiness :=
  let b := {julyAgri true true with gallonCount := 1000,owner := none,purpose := .burnBusiness}
  let z := {fuelLot 25000 with feed := .ester}
  .company Cases.company .standard ⟨[.farmFuel b,.transport z],[],[],true⟩

theorem same_gallon_income_and_credits :
    (fileBusinessReturn producerJuly).map
      (fun v => (v.business.income87,v.business.used.ordinary,v.usTaxable,v.usNetTax)) =
        some (200,730,91360,18456) := by decide +kernel

theorem alcohol_vintage_sunset :
    let old := {currentLot .c40 800 with origin := 2024}
    ((availableYears (asVintage old 0)).contains 2027) ∧
    ((availableYears (asVintage old 0)).contains 2028) = false ∧
    validBusinessLot (currentLot .c40 800) = false ∧
    validBusinessLot (currentLot .c45A 800) = false := by decide +kernel

theorem authorized_and_unused_industrial_lots :
    (fileBusinessReturn (oneCompany (.energyFactory (plantLetter 2000)))).map
      (fun v => (v.business.basisDecrease,v.business.used.ordinary,
        v.business.accounts.map ComponentAccount.unverifiedBackYears)) =
      some (54000,19144,[[2022,2023,2024]]) ∧
    (fileBusinessReturn (oneCompany (.gasCreditBalance (priorGas false)))).map
      (fun v => (v.business.basisDecrease,v.business.used.ordinary,
        v.business.accounts.map ComponentAccount.forward2026)) = some (0,19144,[some 4856]) := by
  decide +kernel

end TaxLaw.BusinessCreditsLaw
