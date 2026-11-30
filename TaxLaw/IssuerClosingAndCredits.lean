import TaxLaw.IssuerTaxablePeriods

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open EnterpriseLaw
open CodeConstructionLaw (Plan Judgments clause readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def chapterEntryName : Venue → String
  | .ordinary23151_1 s => s!"§23151.1({s})" | .bank23181 s => s!"§23181({s})"
  | .finance23183_1 s => s!"§23183.1({s})" | .otherChTwo s => s!"Chapter 2 {s}"
  | .chThree => "Chapter 3" | .other => ""
def repostDetail (power : Correction) (item : Option ErrorOfLaw) : Finding :=
  let correction := item.filter (fun s => withinPower power s.posting.atSection s.proper)
  let change := correction.bind (repost power)
  optionalDate (change.map (·.made)) ++ optionalAmount (change.map (·.tax)) ++
    optionalAmount (change.map (·.interest)) ++ optionalAmount (change.map (·.penalties)) ++
    instructionIf change.isSome s!"Credit the original event under {chapterEntryName ((change.map (·.atSection)).getD .other)}." ++
    reviewIf (item.any (fun i => !cognizable i)) "Check posting dates and subdivision."
def propertyReceipt (x : Demand) : Finding :=
  let owed := (officialReceipt x).isSome
  let r := x.details
  let ok := owed && r.first.valid && r.last.valid && r.first.stamp ≤ r.last.stamp &&
      !r.description.isEmpty && r.rateDenominator > 0
  instructionIf owed "Local tax collector must furnish the property tax receipt." ++
  instructionIf ok s!"{r.description} assessed at ${r.assessedValue}, rate {r.rateNumerator}/{r.rateDenominator}." ++
    amountIf ok r.paid ++ dateIf ok r.first ++ dateIf ok r.last ++
    reviewIf (owed && !ok) "Complete the property description, rate and dates."
def finalPeriodRows (x : FinalTax) (previous : Option FinalPeriod) : List Finding :=
  let last := previous.bind lastCharge
  let old := match last with
    | some (.unoffsettableFloorFinalFraction _ n d) => Effect.rationalDollars n d
    | some (.noAbatementOrRefundForReorganizationMinimumUnoffsettable n) =>
      .instruction s!"Reorganization bars abatement or refund. Minimum ${n} survives offsets."
    | _ => .review "Check the historical measuring period and minimum."
  let good := goodFinal x
  let waived := canWaiveFollowing x == some true
  let timely := good && x.filed18601.stamp ≤ x.extendedDue.stamp
  let limit := Procedure.months x.filed18601 12
  let correct := good && qualifies x && x.satisfiesReferencedCodeForEntity
  let dates := fun b => dateIf b limit ++ optionalDate (x.certificate.filedBySecretary.filter (fun _ => b))
  [[clause (previous.any historical) False old],
   instructionIf (x.yearEnd.year ≥ 1973) "Apply §23151.1, §23153, §23181 or §23183 to the ending year.",
   amountIf waived 0 ++ reviewIf (!good) "Check the final return, statutory certificate and filing dates.",
   dateIf timely x.filed18601,
   instructionIf (good && x.noBusinessHereAfterYear) "No subsequent business in California.",
   dates (correct && !x.forCorporateLLC23038c),dates (correct && x.forCorporateLLC23038c),
   instructionIf (timely && x.designatedFinalAsPrescribed && x.noChapter2ReturnRequiredAfterThisOne)
     "Designated final return. Certificate must be filed before the end of the 12-month period."]
def pendingCloseRows (x : PendingRate) : List Finding :=
  let r := trueUp x
  let v := r.join
  let refund := v.bind (·.chapter6Refund)
  [optionalAmount (v.map (·.payAtMaximum)) ++ optionalAmount (refund.map Prod.fst) ++
    optionalDate (refund.map Prod.snd) ++ reviewIf r.isNone "Verify the §23186 rates, amounts and determination date.",
   optionalAmount (v.map (·.chapter4SecondInstallmentOnDemand))]

inductive IssuerEndCase where
  | levy23154 (x : FranchiseAsset) | posting23155 (x : ErrorOfLaw)
  | retained23182 (x : OtherLevy) | receipt23187 (x : Demand) | posting23188 (x : ErrorOfLaw)
  | offset23503 (x : Credit) (change : Option ErrorOfLaw)
  | filed23331 (x : Delivered) | final23332 (x : FinalTax) (history : Option FinalPeriod)
  | finance233325 (s : Stopping) | pending23333 (s : PendingRate) | help23335 (x : Designation)
  deriving Repr, ToJson, FromJson
def closeAndCreditsPlan : IssuerEndCase → Plan Effect
  | .levy23154 x =>
    let v := substitution x
    let special := v == .assessAnnuallyByBoardAsXIII19MayAssumeNecessaryIntangibles x.productiveActualRealtyAlone
    ⟨"23154",[instructionIf (v == .levySupplanted) "Chapter 2 replaces general franchise ad valorem charges." ++
      instructionIf special "Board assesses special-franchise realty annually under Article XIII §19. Assume necessary rights for productive use and exclude intangible value." ++
      amountIf special x.productiveActualRealtyAlone]⟩
  | .posting23155 x => ⟨"23155",[repostDetail .ordinary (some x)]⟩
  | .retained23182 x =>
    let v := replaced x
    ⟨"23182",[instructionIf (v == some true) "Replaced by the bank or financial corporation tax." ++
      instructionIf (v == some false && x.subjectToApplicableTaxUnderThisPart &&
        classify x.kind != .operating && Franchise.remains x.charge) "Enumerated charge retained.",
      instructionIf (changesOperative x) "Sales and use changes from 1980 and other changes from 1981." ++
      reviewIf v.isNone "Obtain the pre-amendment levy rule."]⟩
  | .receipt23187 x => ⟨"23187",[propertyReceipt x]⟩
  | .posting23188 x => ⟨"23188",[repostDetail .finance (some x)]⟩
  | .offset23503 x change => ⟨"23503",[amountIf true (offsetChapter2 x) ++ repostDetail .wrongChapter change]⟩
  | .filed23331 x =>
    let a := notice x
    ⟨"23331",[optionalDate (a.bind (·.dayUnder23331a)) ++ reviewIf a.isNone "Check delivery and Secretary of State filing dates.",
      optionalDate (a.map (·.responseBy)) ++ instructionIf a.isSome "Recommend certified mail with return receipt in the information program and forms."]⟩
  | .final23332 x h => ⟨"23332",finalPeriodRows x h⟩
  | .finance233325 x => ⟨"23332.5",[reviewIf (!(reviewFinance x).isEmpty)
       "Apply §§23183, 23183.1 and 23183.2. Check the obsolete reference to §23183(d)."]⟩
  | .pending23333 x => ⟨"23333",pendingCloseRows x⟩
  | .help23335 x => ⟨"23335",[instructionIf (advise x) "Final return requests dissolution or withdrawal information.",
      instructionIf (advise x) "FTB must identify all documents required by the FTB and the Secretary of State."]⟩
abbrev issuerClosingCreditsRule := readPlan closeAndCreditsPlan
theorem issuerClosingCredits_cases (k : String) (q : IssuerEndCase) (v : Judgments Effect) :
    resolve (issuerClosingCreditsRule k) q = some v ↔ permits (issuerClosingCreditsRule k) q v :=
  prescribed_effect _ _ _

def misplacedOrdinary := wrongly (.ordinary23151_1 "a") (.ordinary23151_1 "b")
def misplacedFinance := wrongly (.bank23181 "e") (.finance23183_1 "b")
def misplacedChapter := wrongly .chThree (.ordinary23151_1 "c")
def determinedFinancialRate : PendingRate :=
  ⟨true,departed,⟨2025,1,1⟩,1084,1084,884,10840,10840,8840⟩
theorem rate_and_reposting :
    trueUp determinedFinancialRate = some none ∧
    (repost .wrongChapter misplacedChapter).map (·.made) = some ⟨2025,4,30⟩ ∧
    offsetChapter2 ⟨8840,800,true⟩ = 8040 ∧ offsetChapter2 ⟨8840,800,false⟩ = 8840 := by decide +kernel
theorem final_year_timeliness :
    canWaiveFollowing (reliefAt 10) = some true ∧
    canWaiveFollowing (reliefAt 11) = some false ∧
    (notice departed).map (·.dayUnder23331a) = some (some ⟨2025,12,29⟩) ∧
    (notice mailedOnly).map (·.dayUnder23331a) = some none := by decide +kernel
end TaxLaw.CorporateEarningsLaw
