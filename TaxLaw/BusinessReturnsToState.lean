import TaxLaw.ActivityAfterInterruption
import TaxLaw.CompanyBusinessTests

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open California (Date)
open CompanyGroupLaw (NewActivity resumeBill taxOnRevivor)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def firstDayPaymentDue (x : CompanyLife.Resume) : Date :=
  if x.resumes.stamp < x.returnDue.stamp then x.returnDue else x.resumes
theorem restart_deadline_uses_later_date (x : NewActivity) :
    (firstDayPaymentDue x.resume).stamp = CompanyGroupLaw.deadline x := by
  unfold firstDayPaymentDue CompanyGroupLaw.deadline
  split <;> omega

def resumptionRows (x : NewActivity) : List Finding :=
  let a := x.resume
  let r := resumeBill x
  let year := r.join
  let old := year.isSome && a.resumes.year < 2000
  let due := year.bind (·.dueDateAndDelinquency)
  [optionalAmount ((year.filter (fun _ => old)).map (·.annualTax)) ++
     reviewIf r.isNone "Check the taxable year, resumption, return deadline and date of full payment.",
   amountIf old a.unmeasuredCessationTax,
   amountIf old a.minimum,
   optionalAmount ((year.filter (fun _ => !old)).map (·.annualTax)),
   dateIf due.isSome (firstDayPaymentDue a) ++
     instructionIf (due.any Prod.snd) "Delinquent tax provisions apply.",
   instructionIf (r.isSome && a.thenChapter3 && a.stoppedWithoutEnding)
     "Intervening Chapter 3 taxation. Check §23224.5.",
   instructionIf (r.isSome && a.taxYear ≥ 2016) "Amended deadline applies to this taxable year." ++
     reviewIf (year.isSome && a.taxYear < 2016) "Determine the deadline under the historical payment rule."]

inductive ActivityAtRevival where
  | previousYear (priorMeasure : Nat)
  | resumed (cessationMeasure : Nat) (incomeAlreadyTaxed : Bool)
  | firstBusiness
  | idle
  deriving Repr, FromJson, ToJson, DecidableEq

structure RestorationYear where
  suspendedOrForfeited23301On : Date
  starts : Date
  restored : Date
  activity : ActivityAtRevival
  minimum : Nat
  currentMeasure : Nat
  amountUnder23222Through23224 : Nat
  deriving Repr, FromJson, ToJson

def restorationDates (x : RestorationYear) :=
  x.suspendedOrForfeited23301On.valid && x.starts.valid && x.restored.valid &&
    x.suspendedOrForfeited23301On.stamp ≤ x.restored.stamp &&
    x.starts.stamp ≤ x.restored.stamp && x.restored.stamp < (Procedure.months x.starts 12).stamp

def revivalBasis (x : RestorationYear) : CompanyLife.YearOfRevivor :=
  let previous := match x.activity with | .previousYear tax => some tax | _ => none
  let cessation := match x.activity with | .resumed tax false => tax | _ => 0
  let p := CompanyLife.Resume.mk x.restored.year false false false x.restored x.restored
    cessation x.currentMeasure x.minimum
  ⟨p,decide (x.suspendedOrForfeited23301On.stamp < x.starts.stamp),previous,
   x.activity == .firstBusiness,x.amountUnder23222Through23224⟩

def taxOnRestoration (x : RestorationYear) :=
  if restorationDates x then taxOnRevivor (revivalBasis x) else none

def restorationRows (x : RestorationYear) : List Finding :=
  let r := taxOnRestoration x
  let early := r.isSome && x.restored.year < 1972
  let middle := r.isSome && x.restored.year ≥ 1972 && x.restored.year < 2000
  let v := revivalBasis x
  let resumes := match x.activity with | .resumed .. => true | _ => false
  let prepay := fun b => amountIf b x.minimum ++
    instructionIf b "Prepay the minimum for a certificate, in addition to the §23305 arrears, penalties and interest."
  [optionalAmount ((r.filter (fun _ => early)).map Prod.fst) ++ prepay early ++
     reviewIf (!restorationDates x) "Review the §23301 event and taxable year of revivor.",
   optionalAmount ((r.filter (fun _ => middle)).map Prod.fst),
   optionalAmount (v.taxPrevIfActive.filter (fun _ => middle)),
   amountIf (middle && resumes) v.p.unmeasuredCessationTax,
   amountIf (middle && v.firstCommencementDuringRevivor) x.minimum,
   amountIf middle x.minimum,
   prepay middle,
   optionalAmount ((r.filter (fun _ => x.restored.year ≥ 2000)).map Prod.fst)]

inductive RestorationCase where
  | restart23281 (x : NewActivity)
  | revivor23282 (x : RestorationYear)
  deriving Repr, FromJson, ToJson
def restorationPlan : RestorationCase → Plan Effect
  | .restart23281 x => ⟨"23281",resumptionRows x⟩
  | .revivor23282 x => ⟨"23282",restorationRows x⟩
abbrev restorationYearsRule := readPlan restorationPlan
theorem restorationYears_cases (k : String) (q : RestorationCase) (v : Judgments Effect) :
    resolve (restorationYearsRule k) q = some v ↔ permits (restorationYearsRule k) q v :=
  prescribed_effect _ _ _

def restoredIn (year : Nat) (paid : Bool) : RestorationYear :=
  ⟨⟨year-2,12,1⟩,⟨year,1,1⟩,⟨year,11,1⟩,.resumed 5500 paid,800,1600,4400⟩
def restartsFromIncome :=
  let x := CompanyGroupLaw.resumed 15
  {x with resume := {x.resume with thenChapter3 := true}}
theorem no_repeat_on_revivor :
    taxOnRestoration (restoredIn 1999 false) = some (5500,some 800) ∧
    taxOnRestoration (restoredIn 1999 true) = some (800,some 800) ∧
    taxOnRestoration (restoredIn 2000 false) = some (1600,none) ∧
    taxOnRestoration {(restoredIn 2025 false) with suspendedOrForfeited23301On := ⟨2025,1,1⟩} = none :=
  by decide +kernel
theorem restart_payment_deadline :
    resumeBill (CompanyGroupLaw.resumed 15) = some (some ⟨1600,some (20260415,false)⟩) ∧
    resumeBill (CompanyGroupLaw.resumed 16) = some (some ⟨1600,some (20260415,true)⟩) ∧
    resumeBill restartsFromIncome = some none := by decide +kernel
end TaxLaw.CorporateEarningsLaw
