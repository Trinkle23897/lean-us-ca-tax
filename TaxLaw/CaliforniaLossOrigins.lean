import TaxLaw.CompanyBusinessTests
import TaxLaw.LossByMember

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open CarryLaw (Venture Bankruptcy Classes Firms Member countsFor20 classifyFirm businessFacts
  splitFirms tenYears years91 stateLimits reducedBeforeFull powerOfFTB forMember)

inductive CommercialActivity where
  | ordinary | biopharmaceutical | otherQualifyingBiotechnology
  deriving DecidableEq, Repr, FromJson, ToJson

structure EnterpriseVintage where
  business : Venture
  activity : CommercialActivity
  lossAfter465And469 : Nat
  deriving Repr, FromJson, ToJson

/-- Loss amounts attributable to the business are after the at-risk
    and passive limits, at the partnership or S corporation level. -/
def ventureClass (b : EnterpriseVintage) : Option Nat :=
  if b.business.engagedInQualifyingBioActivities != (b.activity != .ordinary) then none
  else classifyFirm b.business

structure AnnualStateLoss where
  selected : EnterpriseVintage
  otherUniqueBusinesses : List EnterpriseVintage
  afterAtRiskAndPassiveVerified : Bool
  timelySpecialProgram : Bool
  applicableFormerNumberingConfirmed : Bool
  court : Bankruptcy
  member : Member
  target : Nat
  yearLoss : Nat
  alreadyAbsorbed : Nat
  amountOfAbsorptionTested : Nat
  carrybackWaived : Bool
  partnershipOrS : Bool := false
  firstEntryFromOutsideState : Bool := false
  formChangeOrNonpurchase : Bool := false
  ftbSourceParagraph : Nat := 0
  ftbShowsNecessity : Bool := false
  specialTransition : Bool := false
  deriving Repr, FromJson, ToJson

def vintageFirms (x : AnnualStateLoss) : Option Firms :=
  let y := x.selected.business.year
  let all := x.selected :: x.otherUniqueBusinesses
  if x.timelySpecialProgram || !all.all (fun b =>
      b.business.year == y && (ventureClass b).isSome) then none
  else
    let a := all.filter (fun t => ventureClass t == some 1)
    let b := all.filter (fun t => ventureClass t == some 2)
    some ⟨y,x.yearLoss,(a.map (·.lossAfter465And469)).sum,
      (b.map (·.lossAfter465And469)).sum,a.length+b.length>1,x.afterAtRiskAndPassiveVerified⟩

def annualClasses (x : AnnualStateLoss) :=
  (vintageFirms x).bind (splitFirms x.applicableFormerNumberingConfirmed)

def memberPositionRows (x : Member) : List Finding :=
  let t := forMember x
  [optionalAmount (t.map (·.originThisYear)),
   optionalAmount (t.map (·.claimedHere)) ++ optionalAmount (t.map (·.subjectHere)),
   balanceIf t.isSome (x.apportionedNetHere+x.allocatedNonbusinessHere)]

def qualifiedPartRows (x : AnnualStateLoss) (newPart : Bool) : List Finding :=
  let split := annualClasses x
  let c := split.getD ⟨0,0,0,0⟩
  let loss := if newPart then x.yearLoss else x.yearLoss-c.newFull
  let full := if newPart then c.newFull else c.smallFull
  let residual := loss-full
  let excess := split.isSome && full>0 && residual>0
  let absorbed := reducedBeforeFull (c,x.amountOfAbsorptionTested)
  [amountIf (split.isSome && full>0) loss,
   amountIf (split.isSome && full>0 && residual==0) full,
   amountIf excess residual, amountIf excess full, amountIf excess c.generalFirst,
   amountIf excess absorbed.1 ++ amountIf excess absorbed.2]

def originPercentageRows (co : Bool) (x : AnnualStateLoss) : List Finding :=
  let b := x.selected.business
  let y := b.year
  let a := annualClasses x
  let valid := !x.timelySpecialProgram
  let rate (n : Nat) := ratioIf (a.isSome && Loss.rate y == n) n 100
  let many := (vintageFirms x).any (·.moreThanOneQualifying)
  [instructionIf valid "Use IRC §172 subject to the state modifications and special elected programs.",
   amountIf (valid && y < 1987) 0,
   amountIf (valid && x.target < 1987 && y < x.target) 0,
   instructionIf valid "Displace the TCJA and CARES changes to the amount deductible under IRC §172(a).",
   optionalAmount (a.map (·.generalFirst)), rate 50, rate 55, rate 60, rate 100,
   instructionIf valid "Disapply §172(b)(2)(C)."] ++
  qualifiedPartRows x true ++ qualifiedPartRows x false ++
  [instructionIf (ventureClass x.selected == some 1 && b.receiptsAfterReturnsAndAllowances < 1000000)
     "Use the new-business classification in the first three taxable years.",
   instructionIf (many && a.isSome) "Apply the confirmed prior ordering to the residual after new-business losses." ++
     reviewIf (many && a.isNone) "Resolve the reference to (b)(2)(B)(i) under the applicable edition.",
   amountIf x.afterAtRiskAndPassiveVerified x.selected.lossAfter465And469] ++
  if co then [optionalAmount ((forMember x.member).map (·.deniedWatersEdge))] else []

def lossCalendar (co : Bool) (x : AnnualStateLoss) : Nat × Nat :=
  let b := x.selected.business
  let ord := if ventureClass x.selected == some 1 then b.year+1-b.startedHere else 0
  let eligibleBack := Loss.californiaBack b.year x.target x.yearLoss x.carrybackWaived
  stateLimits ⟨b.year,ord,x.court.year == b.year && tenYears co x.court,
    x.target,x.yearLoss,eligibleBack-x.alreadyAbsorbed,x.carrybackWaived⟩

def lossCalendarRows (co : Bool) (x : AnnualStateLoss) : List Finding :=
  let y := x.selected.business.year
  let valid := !x.timelySpecialProgram && y ≥ 1987 && (ventureClass x.selected).isSome
  let c := x.court
  let historic := valid && y < 1994 && c.year == y
  let bankruptcy := historic && tenYears co c
  let extra := if historic then years91 c else 0
  let years := lossCalendar co x
  let back := Loss.caBackPercent y
  let backPercent (n : Nat) := ratioIf (valid && back == n) n 100
  let oldNew := valid && y < 2000 && ventureClass x.selected == some 1
  [countIf valid years.1,
   amountIf (valid && back == 0) 0,
   countIf (valid && back > 0) 2 ++ amountIf (valid && back > 0) years.2,
   backPercent 50, backPercent 75, backPercent 100,
   amountIf (valid && x.target < 2011 && x.target < y) 0,
   countIf (valid && y < 2000 && !oldNew && !bankruptcy) 5,
   countIf (valid && 2000 ≤ y && y < 2008) 10,
   instructionIf valid "Use specified historic state windows and the twenty years under subdivision .22.",
   instructionIf valid "Displace IRC §172(b)(1)(D).",
   countIf oldNew years.1,
   countIf (oldNew && years.1 == 8) 8,
   countIf (oldNew && years.1 == 7) 7,
   countIf (oldNew && years.1 == 6) 6,
   countIf (extra>0) (years.1+extra),
   countIf (extra==1) 1, countIf (extra==2) 2, countIf bankruptcy 10] ++
    if co then
      [countIf (historic && c.corporationUnderCourtBefore1994 && c.notLaterThanLastCorporateCourtYear) 10,
       countIf (historic && c.reorganization368a1GAssets) 10]
    else []

def ventureDefinitionRows (x : AnnualStateLoss) : List Finding :=
  let f := x.selected
  let b := f.business
  let known := (ventureClass f).isSome
  let amount := (b.assets.map countsFor20).sum
  let newHere := ventureClass f == some 1
  let bio := known && b.engagedInQualifyingBioActivities && b.year ≥ 1997 &&
    2833 ≤ b.sicCode && b.sicCode ≤ 2836 && !b.anyFDAApproval
  [countIf known ((ventureClass f).getD 0),
   instructionIf (known && b.receiptsAfterReturnsAndAllowances < 1000000) "Eligible small business.",
   instructionIf newHere "First three years of a qualifying new business.",
   instructionIf (x.court.year == b.year) "Test the court proceeding using IRC §368(a)(3).",
   instructionIf x.partnershipOrS "Classify at the S corporation or partnership.",
   reviewIf (!known) "Check year of commencement, activity, asset values and business-level facts.",
   ratioIf known amount b.totalFMV ++ instructionIf (known && 5*amount>b.totalFMV)
      "Existing-business assets exceed 20 percent. Test independent biotechnology authority.",
   amountIf known amount,
   amountIf known ((b.assets.filter (fun z => z.inventorySeller && !z.inventoryBuyer)).map
     (·.fmvAtFirstUseYearEnd)).sum,
   instructionIf b.sameDivisionHerePresentOrInLast36Months
     "The additional activity fails the different SIC division test for prior in-state activities.",
   instructionIf (newHere && x.firstEntryFromOutsideState && b.startedHere ≥ 1994 && 5*amount≤b.totalFMV)
     "First California activity after 1993 qualifies.",
   instructionIf x.formChangeOrNonpurchase "Disregard changes of legal form and test the acquired assets.",
   amountIf known ((b.assets.filter (·.usedBy267Or318)).map countsFor20).sum,
   instructionIf x.formChangeOrNonpurchase "Count transfers with or without consideration.",
   instructionIf bio "Qualifying industry without FDA product approval.",
   countIf bio b.sicCode,
   instructionIf (known && f.activity == .biopharmaceutical)
     "Commercial pharmaceutical products derived from organisms for therapeutic or diagnostic use.",
   instructionIf (known && f.activity == .otherQualifyingBiotechnology)
     "Qualifying commercial biotechnology or controlled pharmaceutical delivery activity."]

def annualNOLRows (co : Bool) (x : AnnualStateLoss) : List Finding :=
  let m := forMember x.member
  let p := powerOfFTB (x.ftbSourceParagraph,x.ftbShowsNecessity,x.selected.business.year,x.specialTransition)
  originPercentageRows co x ++ lossCalendarRows co x ++ ventureDefinitionRows x ++
  (if co then
     [instructionIf m.isSome "Compute the loss and deduction separately for this member under §25108.",
      optionalAmount (m.map (·.originThisYear)), optionalAmount (m.map (·.claimedHere))]
   else [instructionIf x.timelySpecialProgram "Apply the chosen qualified-taxpayer program."]) ++
  [instructionIf p.1 "FTB may issue implementing and anti-avoidance regulations.",
   instructionIf p.2.1 "FTB may reclassify the identified loss as general carryover.",
   instructionIf p.2.2 "Apply the chapter 107 amendments."]

def lossEnterprise (p : Nat) : AnnualStateLoss :=
  { selected := ⟨CarryLaw.newCompany p,.ordinary,40000⟩,
    otherUniqueBusinesses := [], afterAtRiskAndPassiveVerified := true, timelySpecialProgram := false,
    applicableFormerNumberingConfirmed := false,
    court := ⟨1999,false,false,false,false,false⟩, member := CarryLaw.affiliated true,
    target := 2001, yearLoss := 60000, alreadyAbsorbed := 0,
    amountOfAbsorptionTested := 25000, carrybackWaived := false }

theorem classification_at_twenty_percent :
    annualClasses (lossEnterprise 20000) = some ⟨40000,0,10000,50⟩ ∧
    annualClasses (lossEnterprise 20001) = some ⟨0,40000,10000,50⟩ ∧
    (lossCalendar true (lossEnterprise 20000)).1 = 7 ∧
    (lossCalendar true (lossEnterprise 20001)).1 = 5 :=
  by decide +kernel

def secondBackYear (first : Nat) : AnnualStateLoss :=
  let p := lossEnterprise 20000
  let b := { p.selected.business with year := 2013 }
  { p with selected := {p.selected with business := b}, target := 2012,
           yearLoss := 100000, alreadyAbsorbed := first }

theorem carryback_pool_used_once :
    (lossCalendar true (secondBackYear 40000)).2 = 10000 ∧
    (lossCalendar true (secondBackYear 50000)).2 = 0 :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
