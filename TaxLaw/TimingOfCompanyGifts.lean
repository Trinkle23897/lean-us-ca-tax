import TaxLaw.PreservedLandOfCompanies
import TaxLaw.DispositionsOfCaliforniaGifts

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Charity AnnualTaxLaw

structure CompanyTransferCA where
  gift : Gift
  period : GiftPeriod
  verifiedFTB : Bool
  significantPleasureAwayTravel : Bool := false
  lobbying : Advocacy := ⟨false,false,false,false,false⟩
  cashIndianOceanRelief : Bool := false
  electedPriorTsunamiYear : Bool := false
  requiresAppraisal : Bool := false
  householdOrClothing : Bool := false
  conditionGood : Bool := false
  minimalValueForbidden : Bool := false
  fractionalGift : Bool := false
  initialOwnersPermitted : Bool := false
  originalInterestCeiling : Nat := 0
  deadlineReached : Bool := false
  furtherInterestTimely : Bool := false
  substantialDoneePossession : Bool := false
  relatedUse : Bool := false
  recapturablePrior : Nat := 0
  priorInterest : Nat := 0
  easing : Option StateEasement := none
  tiers : List Tier := []
  correctedDeed : Option Deed := none
  deriving Repr, FromJson, ToJson

def acceptableClothes (x : CompanyTransferCA) :=
  clothes x.conditionGood x.minimalValueForbidden x.gift.qualifiedAppraisalAttached (fair x.gift.item)

def exceedsRelevantBasisCA (x : CompanyTransferCA) :=
  let day := x.gift.date
  day.year≥2024 && x.easing.any (fun e =>
    !x.tiers.all (admitted true day (historic (protectedLandCA e))))

def firstCompanyGiftCA (x : CompanyTransferCA) : Option Nat := do
  let p := x.gift
  if p.date.stamp != x.period.payment.stamp || !p.date.valid ||
      !proofDates p.date p.federal || !proofDates p.date p.california ||
      (!x.tiers.isEmpty && x.easing.isNone) then return ← none
  let inYear ← withinGivingYear x.period
  let advocacy := disallowedAdvocacy x.lobbying
  let usable := inYear && p.otherPrerequisitesVerified && x.verifiedFTB &&
    recordsSufficient true true p && !advocacy.1 && !advocacy.2 && !x.significantPleasureAwayTravel &&
    (!x.requiresAppraisal || p.qualifiedAppraisalObtainedAndReported) &&
    (!x.householdOrClothing || acceptableClothes x) &&
    !x.easing.any (fun e => !qualifies (protectedLandCA e)) && !exceedsRelevantBasisCA x
  if !usable then return 0
  let ordinary := value true true false p
  return if x.fractionalGift then
    (if x.initialOwnersPermitted then min ordinary x.originalInterestCeiling else 0) else ordinary

def companyTransferRows (x : CompanyTransferCA) : List Finding :=
  let ins := instructionIf
  let claim := firstCompanyGiftCA x
  let p := x.gift
  let g := x.period
  let paidLate := g.payment.year == 2026 && withinGivingYear g == some true
  let advocacy := disallowedAdvocacy x.lobbying
  let since2010 := p.date.year≥2010
  let frac := fractional x.deadlineReached x.furtherInterestTimely x.substantialDoneePossession
    x.relatedUse x.recapturablePrior x.priorInterest
  let hasLand := x.easing.isSome && p.date.year≥2024
  let denied := exceedsRelevantBasisCA x
  [optionalAmount claim ++ reviewIf claim.isNone "Verify payment, records and period.",
   ins paidLate "Accrual election treats a following-year payment as paid in 2025.",
   ins g.boardAuthorized2025 "Board authorized during return year.",
   dateIf (g.accrual && g.boardAuthorized2025) ⟨2026,4,15⟩,
   ins (g.accrual && g.electedAtFiling) "Election signified on filing as FTB prescribes.",
   ins (g.futureTangibleOrSeverableFixture && !g.interveningRightsExpired && !g.allHeldByUnrelated) "Defer through taxpayer or §24428 related intervening possession.",
   amountIf x.significantPleasureAwayTravel 0,
   ins (fair p.item≥250) "Test contemporaneous §170(f)(8) acknowledgment.",
   ins (generalReceipt p.federal) "Federal substantiation satisfies the corresponding state requirement.",
   amountIf (advocacy.1 || advocacy.2) 0,
   dateIf (tsunami p.date.stamp x.cashIndianOceanRelief x.electedPriorTsunamiYear != p.date.stamp) ⟨2004,12,31⟩,
   ins x.cashIndianOceanRelief "Otherwise deductible cash for victims of the December 26, 2004 tsunami.",
   ins (x.requiresAppraisal && p.california.filed.year≥2010) "Require qualified §170(f)(11)(E) appraisal and appraiser.",
   ins (p.california.filed.year≥2010) "Applies to appraisals for submissions filed since 2010.",
   amountIf (x.householdOrClothing && !acceptableClothes x) 0,
   ins since2010 "Clothing rule effective.",
   ins (isMoney p.item && since2010) "Keep a bank record or donee writing.",
   ins since2010 "Money record rule effective.",
   amountIf x.fractionalGift frac.1 ++ amountIf x.fractionalGift frac.2.1 ++ amountIf x.fractionalGift frac.2.2,
   ins since2010 "Apply §170(o) to fractional gifts.",
   amountIf denied 0 ++ ins hasLand "Check each pass-through tier against 2.5 times aggregate relevant basis and exceptions.",
   ins hasLand "Omit §170(h)(7)(G).",
   ins denied "Apply §19755 listed-transaction limitations period.",
   ins (hasLand && x.easing.any (fun t => historic (protectedLandCA t))) "Require §170(f)(19) statement and information where historic exception invoked.",
   ins (p.date.year≥2024) "Subdivision (l) applies by donation date.",
   optionalDate (x.correctedDeed.bind effectiveDeed)]

def boardGivesCA (day : Nat) : CompanyTransferCA :=
  let g := boardPayment day
  let cash := sampleGift 123 (.cash 29000)
  let notice := {cash.federal with
    received := some g.payment, filed := ⟨2026,7,1⟩, dueIncludingExtension := ⟨2026,10,15⟩}
  { gift := {cash with date := g.payment, federal := notice, california := {notice with received := none}},
    period := g, verifiedFTB := true }

def deductionWithTransfer (x : CompanyTransferCA) (b : CorporateGivingBase) : Option (Nat × Nat) := do
  let before ← firstCompanyGiftCA x
  roomForGifts {b with qualifying2025BeforeCeiling := before}

theorem post_year_gift_before_cap :
    firstCompanyGiftCA (boardGivesCA 15) = some 29000 ∧
    firstCompanyGiftCA (boardGivesCA 16) = some 0 ∧
    deductionWithTransfer (boardGivesCA 15) savedFarmLimit = some (10000,25000) ∧
    deductionWithTransfer (boardGivesCA 16) savedFarmLimit = some (0,25000) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
