import TaxLaw.MethodsForFarmsAndBusiness
import TaxLaw.CapitalizeOrDeduct
import TaxLaw.ResearchPaymentsAndOffsets
import TaxLaw.RestrictedOutlays

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open AnnualTaxLaw

def exceptionForCapitalRows (p : Overhead.CapitalOutlay) : List Finding :=
  let q := CompanyGroupLaw.newConstructionBar p
  let building := p.newBuildingOrPermanentImprovement
  let under := fun (k : Overhead.Exception) => amountIf
    (building && !p.restoringExhaustionAlreadyRecovered && p.separatelyAuthorized == k) p.amount
  [amountIf true q, amountIf (building && !Overhead.excepted true p.separatelyAuthorized) p.amount,
   under .mining,under .conservation,under .fertilizer,under .research,under .special24356_7,
   under .accessibility,amountIf p.restoringExhaustionAlreadyRecovered p.amount]

def razedSiteRows (p : Overhead.Site) : List Finding :=
  let owns := p.ownerOrLesseeOfStructureDemolished
  let result := (CompanyGroupLaw.treatedSite p).join
  [instructionIf owns "Structural demolition.",
   amountIf result.isSome 0 ++ reviewIf (owns && result.isNone) "Verify separately expensed statutory exceptions.",
   amountIf owns p.demolitionCosts,amountIf owns p.netLoss,
   optionalAmount (result.map (·.1)) ++ optionalAmount (result.map (·.2))]

structure UniformMethodCA where
  business : BusinessMethodYear
  inventory : Overhead.Method
  propertyCosts : Overhead.Production
  deriving Repr, FromJson, ToJson

def adjustedMethods (x : UniformMethodCA) : List Finding :=
  let q := x.business.timing
  let m := useAmendment q
  let in2025 := m && q.taxYearStarts / 10000 == 2025
  let yes := fun k => m && q.typeOfChange == k
  let ins := instructionIf
  let farm := accrual447 x.business.agriculture
  let cash := cashTest x.business.cash
  let inv := inventoryAlternative (x.inventory,x.propertyCosts)
  [ins (yes .farming) "Apply amended §447." ++ ins (in2025 && yes .farming && farm==some .accrual) "Accrual required.",
   ins (yes .suspense) "Preserve the existing farm suspense account rules.",
   ins (yes .cash) "Apply amended §448." ++ ins (in2025 && yes .cash && cash.any (·.2)) "Cash method barred.",
   ins (yes .uniformCost) "Apply amended §263A." ++
     optionalAmount (if in2025 && yes .uniformCost then uniformCost x.propertyCosts else none),
   ins (yes .inventory) "Apply amended §471." ++
     ins (in2025 && yes .inventory && inv.any (·.2)) "Small business alternative applies.",
   ins (m && q.methodActuallyChanged) "Taxpayer-initiated, FTB-consented change for §481 under §17551.",
   ins true "Omit TCJA §13102(e)(1).",
   ins (m && !yes .suspense && q.taxYearStarts<20190101) "Elected 2018 early application.",
   ins (yes .suspense && q.priorAccountElection && q.accountEstablished.any (·<20190701)) "Prior suspense account election."]

def uniformBooksRows (x : UniformMethodCA) : List Finding :=
  let q := x.business.timing
  let yes := q.typeOfChange == .uniformCost && useAmendment q
  let current := yes && q.taxYearStarts/10000==2025
  let amount := uniformCost x.propertyCosts
  [optionalAmount (if current then amount else none) ++
     instructionIf true "Apply §263A subject to state exceptions, independently of other capitalization rules.",
   instructionIf (yes && q.taxYearStarts≥20190101) "TCJA §13102(b) applies.",
   instructionIf (yes && q.methodActuallyChanged) "Treat change as requested and approved for §24721.",
   instructionIf true "Omit TCJA §13102(e)(1).",
   instructionIf (yes && q.taxYearStarts<20190101) "Early 2018 election."]

def fabricatorCosts (over : Nat) : UniformMethodCA :=
  ⟨stateMethodAt .uniformCost over,.normal,plantCost over⟩

structure ClinicalAndResearchCA where
  clinicalCreditBefore38 : Nat
  clinicalCurrent : Nat
  reducedClinicalElection : Bool
  stateTaxClass : Research.Kind
  researchCredit : Research.Offset
  researchDeductionBeforeOffset : Nat
  financialS : Bool := false
  deriving Repr, ToJson, FromJson

def stateResearchOffset (p : ClinicalAndResearchCA) :=
  if (p.stateTaxClass matches .sCorp) && p.financialS then Research.coordinate 350 p.researchCredit
  else Research.caOffset p.stateTaxClass p.researchCredit

def avoidResearchOverlap (p : ClinicalAndResearchCA) : List Finding :=
  let drug := if p.reducedClinicalElection then 0 else p.clinicalCreditBefore38
  let r := stateResearchOffset p
  [instructionIf true "§280C(b) clinical expense and capital reductions." ++
     amountIf true (min drug p.clinicalCurrent) ++ amountIf true (drug-p.clinicalCurrent),
   instructionIf true "Research expense and capital reductions." ++
     amountIf true (min r.reducesExpense p.researchDeductionBeforeOffset) ++
     amountIf true (r.reducesExpense-p.researchDeductionBeforeOffset),
   instructionIf true "Exclude the TCJA change in §13206(d)(2)(A) subject to the state override.",
   amountIf true r.earned ++ instructionIf p.researchCredit.timelyReducedCreditElection
     "Apply §§23151, 23186 or 23802 in place of federal §11(b)."]

def researchCurrentCA : ClinicalAndResearchCA := ⟨1200,500,false,.bank,⟨10000,true⟩,10000,false⟩

inductive ProfiteeringRule where
  | original | amended1984 | amended2011
  deriving Repr, DecidableEq, ToJson, FromJson

structure CostsAfterJudgment where
  reliedOn : ProfiteeringRule
  openAtApplicableCutoff : Bool
  facts : Expense.Crime
  deriving Repr, ToJson, FromJson

def costsAfterConviction (p : CostsAfterJudgment) : List Finding :=
  let subject := fun k => p.openAtApplicableCutoff && p.reliedOn == k
  [amountIf true (courtResult (p.openAtApplicableCutoff,p.facts)),
   instructionIf p.facts.priorFinalCaliforniaDetermination
     "Qualifying final California merits judgment against taxpayer or predecessor binds FTB and BOE.",
   dateIf (subject .original) ⟨1982,9,14⟩,
   dateIf (subject .amended1984) ⟨1985,1,1⟩,
   instructionIf (subject .amended2011) "Open on the effective date of 2011 chapter 454."]

def relatedCourtCosts : CostsAfterJudgment := ⟨.amended2011,true,⟨true,false,true,1300,4900⟩⟩

theorem factory_threshold_and_offsets :
    uniformCost (fabricatorCosts 0).propertyCosts = some 0 ∧
    uniformCost (fabricatorCosts 1).propertyCosts = some 262500 ∧
    (stateResearchOffset researchCurrentCA).earned = 8916 ∧
    (stateResearchOffset {researchCurrentCA with stateTaxClass := .sCorp, financialS := true}).earned = 9650 ∧
    courtResult (true,relatedCourtCosts.facts) = 1300 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
