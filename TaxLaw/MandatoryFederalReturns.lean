import TaxLaw.FilingDutyByPerson
import TaxLaw.ReturnDates
import TaxLaw.DeathReporting
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open Returns (ComputeRequest)
deriving instance Repr, ToJson, FromJson for ComputeRequest

-- Compute §1401(a) and (b)(1) per individual. Additional Medicare is
-- computed on the combined wage and SE bases with the joint threshold.
-- Profits here assume US covered nonnegative ordinary Schedule SE trades.
structure CoveredProfits where
  first : Nat
  spouse : Nat
  wages : Wages.Earners
  deriving Repr, ToJson, FromJson

def ordinarySE (t : CoveredProfits) : SE.Earnings :=
  SE.compute t.wages (t.first+t.spouse) t.spouse ⟨.venture true t.spouse,t.first+t.spouse,false⟩

def pairedSE (t : CoveredProfits) : FilingEffect :=
  let bill := ordinarySE t
  .seTaxDollars bill.first.tax bill.spouse.tax (SE.tax bill)

theorem own_profit_only (x : CoveredProfits) :
    pairedSE x = .seTaxDollars (SE.employee x.first x.wages.first).tax
       (SE.employee x.spouse x.wages.spouse).tax
       ((SE.employee x.first x.wages.first).tax + (SE.employee x.spouse x.wages.spouse).tax) := by
  simp [pairedSE,ordinarySE,SE.compute,SE.tax]

def pairedMinimum : CoveredProfits := ⟨399,399,⟨⟨0,0⟩,⟨0,0⟩⟩⟩
theorem two_floors :
    pairedSE pairedMinimum = .seTaxDollars 0 0 0 ∧
    SE.fileSE false (400*30000)=true ∧ SE.fileSE false (400*30000-1)=false ∧
    SE.fileSE true (400*30000)=false := by decide +kernel

-- §6019's charity exception tests every transfer separately. A qualifying
-- charitable deduction by itself does not always excuse filing.
structure GiftItem where
  excluded2503borE : Bool
  deducted2523 : Bool
  deducted2522 : Bool
  wholeInterest : Bool
  separateInterestBelowValueToNon2522RecipientOrUse : Bool
  described2522d : Bool
  deriving Repr, ToJson, FromJson

def giftTerms (g : GiftItem) : Succession.Item709 :=
   ⟨g.excluded2503borE,g.deducted2523,g.deducted2522,
    g.wholeInterest && !g.separateInterestBelowValueToNon2522RecipientOrUse,g.described2522d⟩

def giveReturn (g : GiftItem) := Succession.requires709 (giftTerms g)
theorem gift_claim_exact (g : GiftItem) :
   !giveReturn g ↔ g.excluded2503borE ∨ g.deducted2523 ∨ (g.deducted2522 ∧
      ((g.wholeInterest ∧ ¬g.separateInterestBelowValueToNon2522RecipientOrUse) ∨ g.described2522d)) := by
   simp [giveReturn,Succession.requires709,giftTerms,or_assoc]

structure Estate2025 where
  citizenOrResidentAtDeath : Bool
  worldwideGross : Nat
  situatedInUS : Nat
  adjustedTaxableGifts2001b : List (California.Date × Nat)
  specificExemptionsFormer2521 : List (California.Date × Nat)
  executorCannotFullyReport : Bool
  agencyNotifiedInterestHolder : Bool
  deriving Repr, ToJson, FromJson

def afterDate (day : Nat) (items : List (California.Date × Nat)) :=
  ((items.filter (fun g => g.1.valid && g.1.stamp>day)).map Prod.snd).sum

def taxableEstateFiling (q : Estate2025) : Succession.Filing :=
  ⟨q.citizenOrResidentAtDeath,(if q.citizenOrResidentAtDeath then q.worldwideGross else q.situatedInUS),
    afterDate 19761231 q.adjustedTaxableGifts2001b,afterDate 19760908 q.specificExemptionsFormer2521⟩

def estateOnBoundary : Estate2025 :=
   ⟨false,2000000,57000,[(⟨1977,1,1⟩,3000)],[],true,true⟩

theorem us_assets_control :
    Succession.mandated (taxableEstateFiling estateOnBoundary)=false ∧
    Succession.mandated (taxableEstateFiling {estateOnBoundary with situatedInUS:=57001})=true :=
    by decide +kernel

inductive MandatoryReturn where
 | reportIncome (caseFile : ReturnFile)
 | omitComputedTax (request : ComputeRequest)
 | reportSelfEmployment (nra : Bool) (netIn30000ths : Int) (joint : Option CoveredProfits)
 | executorReports (deceased : Estate2025)
 | annualGifts (calendarYearGifts : List GiftItem)
 deriving Repr, ToJson, FromJson

def selectedReturn : MandatoryReturn → Plan FilingEffect
 | .reportIncome q => federalFilingPlan q
 | .omitComputedTax m =>
   ⟨"US:6014",[
     [fileNotice (Returns.mayOmitTax m) false
       "On prescribed election omit §1 tax. Secretary computes it and mails notice of amount payable."],
     [fileNotice true false "Secretary must prescribe implementing regulations."],
     [fileNotice (!m.onlyEmployeeDividendsOrInterest) false "Regulations may admit additional classes of income."],
     [fileNotice (m.nonWage>100) false "May extend by regulation beyond the $100 limit for sources other than withheld wages."],
     [fileNotice (m.gross≥10000) false "May extend by regulation to higher incomes."],
     [fileNotice (m.itemized || m.described6012a1Ci) false "May extend by regulation to itemizers and reduced dependent standard deductions."],
     [fileNotice true false "Rules must determine joint permission or requirement, joint and several liability, and different elections by spouses."]]⟩
 | .reportSelfEmployment nra amount joint =>
   let pair := joint.getD pairedMinimum
   ⟨"US:6017",[[clause True False (.dutyToFile (SE.fileSE nra amount)),
      clause joint.isSome False (pairedSE pair),
      clause joint.isSome False (.includeDollars "Additional Medicare worksheet on joint bases"
         (ordinarySE pair).additionalMedicare)]]⟩
 | .executorReports q =>
   let estate := taxableEstateFiling q
   let above := Succession.mandated estate
   let incomplete := above && q.executorCannotFullyReport
   ⟨"US:6018",[
     [clause estate.citizenOrDomiciled False (.dutyToFile above)],
     [clause (¬estate.citizenOrDomiciled) False (.dutyToFile above)],
     [clause True False (.boundary "Estate threshold after reduction and zero floor"
          (Succession.reducedThreshold estate))],
     [clause True False (.includeDollars "Adjusted taxable gifts after December 31, 1976" estate.adjustedTaxableGifts)],
     [clause True False (.includeDollars "Specific exemption after September 8, 1976" estate.specificExemption)],
     [fileNotice incomplete false "Executor must describe the unreported part and name every legal or beneficial holder.",
      fileNotice (incomplete && q.agencyNotifiedInterestHolder) false "Notified holder must report the affected part."]]⟩
 | .annualGifts gifts =>
   ⟨"US:6019",[
     [fileNotice (!gifts.isEmpty) false "Test each calendar-year gift."],
     [fileNotice (gifts.any GiftItem.excluded2503borE) false "Except transfers excluded by §2503(b) or (e)."],
     [fileNotice (gifts.any GiftItem.deducted2523) false "Except transfers with a §2523 deduction."],
     [fileNotice (gifts.any GiftItem.deducted2522) false "Condition §2522 exception on either charity route."],
     [fileNotice (gifts.any (fun g => g.deducted2522 && g.wholeInterest)) false "Entire interest required for route (A)."],
     [fileNotice (gifts.any (fun g => g.deducted2522 && (giftTerms g).entireAndNoOtherGiftToNoncharity)) false
         "No bargain transfer of another interest to a nonqualifying person or use. Route (A) applies."],
     [fileNotice (gifts.any (fun g => g.deducted2522 && g.described2522d)) false "Route (B) applies."],
     [clause True False (.dutyToFile (gifts.any giveReturn))]]⟩

theorem one_reportable_gift_suffices (xs : List GiftItem) :
   claimAt (decidePlan (selectedReturn (.annualGifts xs))) 7 0 =
     some (.enacted (.dutyToFile true)) ↔ ∃ g ∈ xs, giveReturn g := by
  rw [decision_at]
  change some (Judgment.enacted (FilingEffect.dutyToFile (xs.any giveReturn))) = _ ↔ _
  simp [List.any_eq_true]

abbrev MandatoryReturnOutcome := Judgments FilingEffect
abbrev dutyReviewRule := readPlan selectedReturn

theorem dutyReview_cases (k : String) (x : MandatoryReturn) (v : MandatoryReturnOutcome) :
    resolve (dutyReviewRule k) x=some v ↔ permits (dutyReviewRule k) x v :=
  prescribed_effect (dutyReviewRule k) x v
end TaxLaw.CodeConstructionLaw
