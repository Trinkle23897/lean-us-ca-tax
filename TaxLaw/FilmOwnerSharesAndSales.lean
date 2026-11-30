import TaxLaw.CaliforniaScreenRates

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Incentives StateCreditLaw

def earningsAndHolderRows (corp : Bool) (p : Program) (x : LightAndCamera) : List Finding :=
  let c := x.ledger
  let n := productionsCertified p x
  let k := x.project.charges
  let dollars := amountIf true
  let prior := x.screen.priorAnnualAward
  let renewal := 0 < prior
  let check := instructionIf true
  List.flatten [
    [optionalAmount n,ratioIf (x.owner == .ownerShare) x.shareBP 10000],
    if corp then [optionalAmount ((screenOwnership corp p x).filter fun _ => x.owner == .sEntity) ++
       instructionIf (x.stage.isNone && x.owner == .sEntity) "Deny use against S corporation tax." ++
       instructionIf (x.stage.isSome && x.owner == .sEntity) "FTB 3541 permits one third of soundstage credit at S entity level."] else [],
    if p == .first then [] else [amountIf (completeScreenCosts p x) k.qualifiedVisual],
    [dollars (includedScreenWages c),dollars c.withheld,dollars (deductibleCrewBenefits c),
     dollars c.qualifyingLoanOut,dollars c.contractor,dollars (grossScreenWages c-includedScreenWages c),
     dollars c.reuseLicensingAndResiduals,dollars c.development,dollars c.marketing,dollars c.excludedCreativeTalent],
    if p == .fourth then
      [amountIf renewal (recurringFilmAmount x),amountIf renewal prior,countIf renewal x.screen.yearsSinceInitialAllocation,
       ratioIf renewal 3 100,check "Fixed first allocation and elapsed fiscal years.",
       amountIf renewal prior,check "Count full or partial fiscal years since base year."] else [],
    if p == .third || p == .fourth then [instructionIf renewal "Earlier approved series allocation letter."] else [],
    [check "Supplemental exhibition payments are residuals.",check "Reuse in original medium.",
     check "Secondary markets follow the original release.",
     instructionIf (x.screen.format == .relocated && kindOfProduction p x) "Qualifying relocation, including primary incentive certification."],
    if p == .second || p == .third then [dollars x.project.allVisualCosts] else []
  ]

def creditTransferRows (corp : Bool) (p : Program) (x : LightAndCamera) : List Finding :=
  let amount := screenOwnership corp p x
  let assigned := x.assigned > 0
  let election := instructionIf assigned
  let sale := x.sold
  let first := p == .first
  let extended := p == .second || p == .third
  let fourth := p == .fourth
  let transfers := assigned || sale.isSome || x.owner == .unrelatedBuyer || x.owner == .affiliatedBuyer
  let check := instructionIf transfers
  let affiliate := instructionIf (x.owner == .affiliatedBuyer || assigned) "Assigned affiliate treated as qualified taxpayer."
  let buyer := instructionIf (x.owner == .unrelatedBuyer || sale.isSome) "Purchaser treated as qualified taxpayer."
  let t := filmUseAfterSales corp p x
  let use := optionalAmount (t.map (·.balance.used)) ++ optionalAmount (t.map (·.balance.carried)) ++
    optionalAmount (t.map (·.balance.expired)) ++ countIf t.isSome ((t.map (·.lastOrdinaryYear)).getD 0)
  let old := first || p == .second
  List.flatten [
    if corp then
      [amountIf (amount.isSome && assigned) x.assigned ++
       election (if old then "Excess-tax test unless §23696. Test 100% voting common stock under frozen 1993 law."
         else "Treat disregarded SMLLC as corporation for assignment. Test 100% voting common stock under §25110(b)."),
       election "Annual election.",election "Issuer selects method.",election "Irrevocable for current year.",
       election "Show subsequent changes on both sides' returns.",election "Report assignment to FTB."] else [],
    if corp && fourth then [election "Determine affiliation at year end."] else [],
    [optionalAmount ((sale.filter fun _ => amount.isSome).map (·.proposed)),
     instructionIf sale.isSome "Report buyer, identification, face and consideration before sale."],
    if !extended then [use] else [],
    [instructionIf sale.isSome "Single buyer, no resale.",check "Recipient subject to credit requirements.",
     optionalAmount amount ++ reviewIf (amount.isNone && transfers) "No transfer of amounts claimed. Check cap, eligibility and reporting.",
     instructionIf (sale.any (fun q => (independentSale q).2)) "FTB may disallow either duplicate claim while assessment remains open.",
     check "Reporting procedure exempt from APA.",
     check (if corp then
       (if old then "§23036(i) inapplicable to sale." else "§23036(g) and (i) inapplicable to sale or assignment.")
       else "§17039(g) inapplicable to sale.")],
    if !corp then [buyer] else if fourth then
      [check "Apply successor qualification.",buyer,affiliate]
    else [check "Apply successor qualification.",affiliate,buyer],
    if extended then
      [use,instructionIf (t.any (·.participantRequired)) "Years 10–15 require a qualifying participant in Program 4.",
       instructionIf (t.any (·.barredThisYear)) "Skip this year without extending or canceling remaining years.",
       countIf t.isSome ((filmParticipants corp x).filter participating).length,
       instructionIf (x.creditYear ≥ 2025 && x.stage.isNone) "Apply January 1, 2025 extension including expired carryovers."] else []
  ]

def earlyFilmEntries (corp : Bool) (p : Program) (x : LightAndCamera) :=
  List.flatten [filmRateRows corp p x,definitionsOfScreenWork p x,screenFormatRows p x,
    earningsAndHolderRows corp p x,creditTransferRows corp p x]
end TaxLaw.CorporateEarningsLaw
