import TaxLaw.CorporateYearWithConsent

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Norm clause)

structure ServicePay where
  compensation : Nat
  attributedValue : Nat
  solelyFromPartner : Nat
  outstanding : Nat
  rankAfterExclusions : Nat
  deriving Repr, FromJson, ToJson
def largeShareholder (e : ServicePay) :=
  0 < e.outstanding && 20*(e.attributedValue-e.solelyFromPartner) ≥ e.outstanding
def amongFive (e : ServicePay) :=
  largeShareholder e && 1 ≤ e.rankAfterExclusions && e.rankAfterExclusions ≤ 5

structure SoftwareSpending where
  allocable162Only : Nat
  specificallyAllowed174or174Aor195 : Nat
  servicePayIncluded : List ServicePay
  deriving Repr, FromJson, ToJson
def excludedServicePay (e : SoftwareSpending) :=
  ((e.servicePayIncluded.filter amongFive).map (·.compensation)).sum
def allocableSoftware (e : SoftwareSpending) :=
  e.allocable162Only + e.specificallyAllowed174or174Aor195 - excludedServicePay e

structure SoftwareHistory where
  licenseRoyalties : Nat
  activeDevelopmentManufactureOrProduction : Bool
  producedByCompanyOrPredecessorInBusiness : Bool
  directlyRelated : Bool
  current : SoftwareSpending
  precedingLatestFirst : List (Nat × SoftwareSpending)
  precedingYearsOfExistence : Nat
  yearsSinceLaterOfFormationOrFirstSoftwareBusiness : Nat
  -- The §543(d)(5)(B) recomputation is specific to the royalty inquiry.
  -- Keep cross-category recomputations independent of the final PHC total.
  residualExcludingCFCInterestRentsAndMinerals : Nat
  interestOtherwiseCounted : Nat
  adjustedRentAndMineralForRecomputation : Nat
  relatedCorporationIn1504aGroupMeetsAllForSameSoftware : Bool
  deriving Repr, FromJson, ToJson
def firstHistory (s : SoftwareHistory) := s.precedingLatestFirst.take 4
def softwareHistoryComplete (s : SoftwareHistory) :=
  (firstHistory s).length == min 4 s.precedingYearsOfExistence
def activeSoftware (s : SoftwareHistory) :=
  s.activeDevelopmentManufactureOrProduction &&
    (s.producedByCompanyOrPredecessorInBusiness || s.directlyRelated)
def softwareReceipts (s : SoftwareHistory) (gross : Nat) :=
  gross > 0 && 2*s.licenseRoyalties ≥ gross
def currentCosts (s : SoftwareHistory) (gross : Nat) :=
  decide (4*allocableSoftware s.current ≥ gross)
def historicalCosts (s : SoftwareHistory) (gross : Nat) :=
  let earlier := firstHistory s
  softwareHistoryComplete s &&
    4*(allocableSoftware s.current + (earlier.map (fun p => allocableSoftware p.2)).sum)
      ≥ gross + (earlier.map Prod.fst).sum
def activityConditions (s : SoftwareHistory) (gross : Nat) :=
  activeSoftware s && softwareReceipts s gross && (currentCosts s gross || historicalCosts s gross)
def interestWindow (s : SoftwareHistory) (gross : Nat) :=
  s.yearsSinceLaterOfFormationOrFirstSoftwareBusiness < 5 && activityConditions s gross
def softwareRecomputedIncome (s : SoftwareHistory) (gross : Nat) :=
  s.residualExcludingCFCInterestRentsAndMinerals + s.adjustedRentAndMineralForRecomputation +
    if interestWindow s gross then 0 else s.interestOtherwiseCounted
def licensedActive (s : SoftwareHistory) (gross divFifths : Nat) :=
  s.licenseRoyalties > 0 && (s.relatedCorporationIn1504aGroupMeetsAllForSameSoftware ||
    (activityConditions s gross && 2*divFifths + gross ≥ 10*softwareRecomputedIncome s gross))

theorem controlled_member_qualifies (s : SoftwareHistory) (gross paid : Nat)
    (licensed : 0 < s.licenseRoyalties) (group : s.relatedCorporationIn1504aGroupMeetsAllForSameSoftware) :
    licensedActive s gross paid := by simp [licensedActive,licensed,group]
theorem precise_distribution_threshold (computed gross dividendFifths : Nat) :
    2*dividendFifths + gross ≥ 10*computed ↔
      2*dividendFifths ≥ 10*computed - gross := by omega
theorem partner_only_shares :
    let p := ServicePay.mk 10000 5 0 100 5
    amongFive p ∧ ¬amongFive {p with solelyFromPartner := 1} ∧
      ¬amongFive {p with rankAfterExclusions := 6} := by decide +kernel

/-- Source rows for §543(d)(1)–(6). Financial amounts are whole dollars,
    except the post-close distribution and the ten-percent test. -/
def softwareRows (s : SoftwareHistory) (gross : Nat) (d : DividendPeriod) (net545 : Int)
    (valid : Bool) : List (List (Norm Effect)) :=
  let relevant := valid && s.licenseRoyalties > 0
  let paid := rentalDividendFifths d net545
  let basis := softwareRecomputedIncome s gross
  let active := licensedActive s gross paid
  let group := s.relatedCorporationIn1504aGroupMeetsAllForSameSoftware
  let signal := fun (test : Bool) msg => [clause (relevant ∧ test) False (Effect.instruction msg)]
  let money := fun n => [clause relevant False (Effect.dollars n)]
  [signal active "Active business computer software royalties.",
   money s.licenseRoyalties,
   signal active "Requirements met directly or through group member.",
   signal (activeSoftware s) "Active and attributable to business.",
   signal s.activeDevelopmentManufactureOrProduction "Active software trade or business.",
   signal (s.producedByCompanyOrPredecessorInBusiness || s.directlyRelated) "Covered software.",
   signal s.producedByCompanyOrPredecessorInBusiness "Company or predecessor production.",
   signal s.directlyRelated "Directly related to this business.",
   signal (softwareReceipts s gross) "At least half of ordinary gross.",
   signal (currentCosts s gross || historicalCosts s gross) "Deduction threshold reached.",
   [clause (relevant ∧ currentCosts s gross) False (.dollars (allocableSoftware s.current))],
   signal (historicalCosts s gross) "Average costs meet the 25% test.",
   signal (s.precedingYearsOfExistence < 4) "Use actual period of existence.",
   money s.current.allocable162Only,
   money (excludedServicePay s.current),
   signal (s.current.servicePayIncluded.any (!largeShareholder ·)) "Ignore shareholders below 5%.",
   signal (s.current.servicePayIncluded.any (·.solelyFromPartner > 0)) "Disregard partner-only attribution.",
   [clause relevant False (.rationalDollars paid 5)],
   money (paidNow d),
   [clause relevant False (.rationalDollars (phcFollowingFifths d net545) 5)],
   money (allConsents d),
   [clause relevant False (.rationalDollars (10*basis-gross) 10)],
   money basis,
   signal true "Disregard §543(a)(1)(C) dividends.",
   [clause (relevant ∧ interestWindow s gross) False (.dollars s.interestOtherwiseCounted)],
   signal (s.yearsSinceLaterOfFormationOrFirstSoftwareBusiness < 5) "First five taxable years of the specified period.",
   signal (activityConditions s gross) "Activity, receipts and expense tests met.",
   money s.adjustedRentAndMineralForRecomputation,
   signal group "Affiliate provision applies.",
   money s.licenseRoyalties,
   signal group "Another member qualifies for this software.",
   signal group "Treat recipient as satisfying paragraphs (2) through (5).",
   signal group "Group determined under §1504(a)."]

def softwareFirm : SoftwareHistory :=
  ⟨60000,true,true,false,⟨12000,13000,[]⟩,[],0,0,5000,7500,0,false⟩
theorem software_interest_period :
    licensedActive softwareFirm 100000 0 ∧
    ¬licensedActive {softwareFirm with yearsSinceLaterOfFormationOrFirstSoftwareBusiness := 5} 100000 12499 ∧
    licensedActive {softwareFirm with yearsSinceLaterOfFormationOrFirstSoftwareBusiness := 5} 100000 12500 :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
