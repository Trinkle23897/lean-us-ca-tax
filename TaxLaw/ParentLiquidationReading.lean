import TaxLaw.CaliforniaLiquidationDates

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def exchangeOnLiquidation (x : EndingOwner) : List Finding :=
  let r := receiptAtEnd x
  let pay := r.filter (fun v => v.characterization == .stockExchange)
  [optionalAmount (pay.map (·.exchange)) ++
     instructionIf pay.isSome "Payment for the surrendered stock." ++
     reviewIf r.isNone "Check timing, history, payment for stock, partial payments and §§332 and 165(g).",
   optionalAmount (pay.map (·.under301)) ++
     instructionIf (pay.any (fun v => v.dividend > 0)) "Preserve §301 for the §316(b)(2)(B) portion.",
   balanceIf pay.isSome ((pay.map (·.exchangeGain)).getD 0) ++
     instructionIf pay.isSome "§1001. Use applicable allocated basis and check separate recognition limits."]
def upstreamReceiptRows (x : EndingOwner) : List Finding :=
  let p := x.dates
  let terms := endingTerms p
  let r := receiptAtEnd x
  let ready := validEnding x && x.corporation && Reorg.full terms
  let qualifies := r.any (fun v => enjoys332 v.characterization)
  let continuous := ready && DRD.held (continuousDirect x.parentHistory) 8000
  let selected := x.foreignRecipient
  let respondent := ready && selected.isSome
  let redirected := respondent && selected.any (foreignHoldingCompany p.on)
  let ordinary := redirected && !selected.any (·.distributeeCFC957)
  let multiple := continuous && p.seriesUnderPlan && !terms.allWithinOneTaxableYear
  [amountIf qualifies 0 ++
     instructionIf (r.any (·.provisional)) "Nonrecognition and basis are provisional under Reg. §1.332-4." ++
     reviewIf r.isNone "Verify plan, continuous ownership, proof of payment for shares and filing requirements.",
   instructionIf (ready && x.receivesAtLeastSomeForShares && p.remainedInLiquidation)
     "Distribution in windup. Test both ownership and timely completion.",
   instructionIf continuous "The parent continuously owns §1504(a)(2) stock.",
   dateIf (continuous && terms.allWithinOneTaxableYear) p.through ++
     instructionIf (continuous && terms.allWithinOneTaxableYear && p.derivesFromShareholderResolution)
       "The shareholder resolution authorizing distribution of all assets suffices even without a deadline.",
   dateIf multiple (latest332 p) ++
     instructionIf (multiple && qualifies) "Transfer all property within three years from the first taxable year close." ++
     instructionIf (r.any (·.recomputeEarlierYears))
       "Recompute every affected year without §§332 and 334(b). Pay the additional tax promptly.",
   instructionIf multiple
     "File each year's assessment waiver through at least one year beyond the final year's assessment period. Supply any required bond." ++
     instructionIf ready "Local characterization or absence of dissolution is immaterial." ++
     instructionIf (ready && p.minority354And361Transfers) "The §§361 and 354 minority exchanges do not bar treatment.",
   amountIf (qualifies && x.ricOrReitPaidDeduction.isSome) (x.ricOrReitPaidDeduction.getD 0) ++
     instructionIf (qualifies && x.ricOrReitPaidDeduction.isSome) "Include the RIC or REIT dividends-paid deduction as a dividend.",
   instructionIf redirected "Foreign recipient of an applicable holding company's liquidation.",
   instructionIf ordinary "Set aside §§332(a) and 331.",
   amountIf ordinary x.netPaidForShares ++ instructionIf ordinary "Determine distribution character under §301.",
   instructionIf respondent "Test the holding company and affiliation.",
   instructionIf redirected "Applicable domestic holding company.",
   instructionIf (respondent && selected.any (·.domesticCommonParent)) "Domestic common parent.",
   instructionIf (respondent && selected.any (·.directlyOwnedByThisDistributee)) "Foreign distributee owns shares directly.",
   instructionIf (respondent && selected.any (·.assetsSubstantiallyMemberShares)) "Substantially all assets are member stock.",
   dateIf (respondent && selected.any (shortExistence p.on)) (anniversaryBefore p.on 5),
   instructionIf respondent "Apply §1504(a) without §1504(b)(2).",
   instructionIf (redirected && !ordinary) "For a §957 CFC use §331.",
   instructionIf respondent "Check anti-abuse regulations and qualifying active-business periods under §332(d)(4)."]
def transition633Rows (x : GeneralUtilitiesDates) : List Finding :=
  let ok := valid633 x
  let n := 5000000-excluded633 x
  [shareIf ok (x.gainOrLoss.natAbs*n) 5000000 ++
     instructionIf (ok && x.gainOrLoss < 0) "Loss subject to the amendments." ++
     instructionIf (ok && x.gainOrLoss ≥ 0) "Gain subject to the amendments." ++
     reviewIf (!ok) "Verify effective dates and historical contract, control and value exceptions.",
   instructionIf (ok && x.claimedOtherTransition) "Exclude the other transition rules specified in §24461(b).",
   instructionIf ok "Apply Pub. L. 100-647 §1006(g)(1)–(8) declaratorily over the prescribed periods."]
def waterTransferRows (w : WaterDistrictTransfer) : List Finding :=
  let ok := validDistrict w
  let receipts := waterFacts w
  [amountIf (districtExempt w) 0 ++
     instructionIf (districtExempt w) "Transfer of the assets and specified riparian and operating rights is exempt." ++
     reviewIf (!ok) "Verify company, service district, title and income history.",
   instructionIf (ok && w.substantiallyAllAssetsSolelyForServiceAssumption)
     "Service obligation assumed for all or substantially all assets.",
   dateIf (ok && w.title.stamp ≤ 20080101) w.title,
   amountIf ok receipts.restrictedReceiptsDuringPeriod ++ amountIf ok receipts.duringPeriod ++
     instructionIf (ok && 85*receipts.duringPeriod ≤ 100*receipts.restrictedReceiptsDuringPeriod)
       "At least 85% came from shareholder assessments solely for losses and expenses."]
inductive EndingRecipient where
  | exchanged331 (x : EndingOwner)
  | parent332 (x : EndingOwner)
  | winding346 (p : WindupDates)
  | transition24461 (x : GeneralUtilitiesDates)
  | district24473 (x : WaterDistrictTransfer)
  deriving Repr, FromJson, ToJson
def endingRecipientPlan : EndingRecipient → Plan Effect
  | .exchanged331 x => ⟨"US:331",exchangeOnLiquidation x⟩
  | .parent332 x => ⟨"US:332",upstreamReceiptRows x⟩
  | .winding346 p =>
    let series := calendarWindup p && p.seriesUnderPlan && Reorg.full (endingTerms p)
    ⟨"US:346",[instructionIf series "A distribution in a planned series redeeming all shares is in complete liquidation.",
       instructionIf (calendarWindup p) "Apply regulations preventing avoidance of TEFRA §222(a),(b) through §§355,351 or other provisions."]⟩
  | .transition24461 x => ⟨"24461",transition633Rows x⟩
  | .district24473 x => ⟨"24473",waterTransferRows x⟩
abbrev endingRecipientsRule := readPlan endingRecipientPlan
theorem endingRecipients_cases (k : String) (q : EndingRecipient) (r : Judgments Effect) :
    resolve (endingRecipientsRule k) q = some r ↔ permits (endingRecipientsRule k) q r :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
