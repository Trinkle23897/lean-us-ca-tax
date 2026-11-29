import TaxLaw.BooksBoth

namespace TaxLaw.Alt
open Lean SourceReading

def related25 (voteBps valueBps : Nat) (relatedToOwnerOrPayer267_707 related482 : Bool) :=
  voteBps ≥ 2500 || valueBps ≥ 2500 || relatedToOwnerOrPayer267_707 || related482

structure Derivative where
  covered : Bool
  markToMarket : Bool
  ordinaryItems : Bool
  reportingSatisfied : Bool
  paymentIndependentlyErodes : Bool
  assignedToNonderivative : Bool
  deriving Repr, ToJson, FromJson

def qualifiedDerivative (x : Derivative) :=
  x.covered && x.markToMarket && x.ordinaryItems && x.reportingSatisfied &&
    !x.paymentIndependentlyErodes && !x.assignedToNonderivative

def excludeSurrogateBefore (formed : Nat) := formed ≤ 20171109 |> decide

inductive ErosionKind where
  | ordinaryDeduction | depreciation | reinsurance | surrogate | serviceCostException
  | excluded172_245A_250 | derivative (x : Derivative)
  deriving Repr, ToJson, FromJson

/-- Disjoint amounts after the exceptions, including the separation
    of any service markup. One row per type and withholding rate.
    'related' includes all foreign-party or surrogate requirements. -/
structure BenefitLine where
  kind : ErosionKind
  onCompanyReturn : Bool
  foreignRelatedOrInversion : Bool
  deductionOrReduction : Nat
  actual871or881WithheldBps : Nat
  deriving Repr, ToJson, FromJson

def notEroding : ErosionKind → Bool
  | .serviceCostException | .excluded172_245A_250 => true
  | .derivative d => qualifiedDerivative d
  | _ => false

def grossReduction : ErosionKind → Bool
  | .reinsurance | .surrogate => true
  | _ => false

def counted59A (r : BenefitLine) :=
  if !r.foreignRelatedOrInversion || notEroding r.kind then 0 else
    let excludedBps := (r.actual871or881WithheldBps * 10000 + 1500) / 3000
    r.deductionOrReduction - (r.deductionOrReduction * excludedBps + 5000) / 10000

def denominator59A (r : BenefitLine) :=
  if notEroding r.kind then 0 else
    if grossReduction r.kind then counted59A r else r.deductionOrReduction

def interest163j (related unrelated disallowed : Nat) :=
  (related-(disallowed-unrelated),unrelated-disallowed)

theorem disallow_unrelated_first (r u dis : Nat) :
    let p := interest163j r u dis
    p.1+p.2 = r+u-dis ∧ (dis ≤ u → p.1 = r) := by unfold interest163j; omega

theorem withholding_all (r : BenefitLine) (h : r.actual871or881WithheldBps = 3000) :
    counted59A r = 0 := by unfold counted59A; simp [h]; omega

theorem valid_fraction (r : BenefitLine) :
    counted59A r ≤ denominator59A r := by
  unfold denominator59A
  split
  · simp [counted59A, *]
  · split
    · exact Nat.le_refl _
    · unfold counted59A; split
      · exact Nat.zero_le _
      · exact Nat.sub_le _ _

def rate59A (yr : Nat) (bankDealer : Bool) :=
  if yr < 2018 then 0 else (if yr = 2018 then 500 else if yr < 2026 then 1000 else 1050) +
    if bankDealer then 100 else 0

def addback172 (lossYear percentageBps allowed : Nat) :=
  if lossYear < 2018 then 0 else (allowed*percentageBps+5000)/10000

/-- Tax credits allowed and allocable after the ordering rules. -/
structure ErosionCase where
  ordinaryCorporation : Bool
  meetsAggregatedReceipts : Bool
  bankDealerRulesAfterExceptions : Bool
  classifiedGroupPayments : List BenefitLine
  otherIncludedGroupDeductions : Nat
  modifiedIncomeBeforeErosionBenefits : Int
  regular26 : Nat
  allowedChapterCredits : Nat
  research41 : Nat
  applicable42_45_48 : Nat
  categoriesAndGroupConfirmed : Bool
  deriving Repr, ToJson, FromJson

structure ErosionResult where
  groupAmount : Nat
  denominator : Nat
  companyAmount : Nat
  subject : Bool
  thresholdPercent : Nat
  rateBps : Nat
  modified : Nat
  minimum : Nat
  without42_45_48 : Nat
  protected42_45_48 : Nat
  tax : Nat
  deriving Repr, ToJson, DecidableEq

def erosionCase (x : ErosionCase) :=
  x.categoriesAndGroupConfirmed &&
  x.classifiedGroupPayments.all (fun r => r.actual871or881WithheldBps ≤ 3000) &&
  x.allowedChapterCredits ≤ x.regular26 && x.research41+x.applicable42_45_48 ≤ x.allowedChapterCredits

def eroding (x : ErosionCase) : ErosionResult :=
  let z := x.classifiedGroupPayments
  let num := (z.map counted59A).sum
  let den := x.otherIncludedGroupDeductions+(z.map denominator59A).sum
  let own := ((z.filter BenefitLine.onCompanyReturn).map counted59A).sum
  let bank := x.bankDealerRulesAfterExceptions
  let applies := Corp.beatSubject (x.ordinaryCorporation && x.meetsAggregatedReceipts) ⟨bank,num,den,0⟩
  let rate := rate59A 2025 bank
  let base := (x.modifiedIncomeBeforeErosionBenefits+own).toNat
  let target := if applies then (rate*base+5000)/10000 else 0
  let preliminary := target - (x.regular26 - (x.allowedChapterCredits-x.research41))
  let protectedPart := Corp.eighty (min x.applicable42_45_48 preliminary)
  ⟨num,den,own,applies,if bank then 2 else 3,rate,base,target,preliminary,protectedPart,preliminary-protectedPart⟩

def baseErosion : Article "US:59A" := ⟨direct erosionCase eroding⟩

theorem protected_only_once (x : ErosionCase) :
    let r := eroding x
    r.tax+r.protected42_45_48 = r.without42_45_48 ∧
    r.protected42_45_48 ≤ x.applicable42_45_48 ∧ (r.subject = false → r.tax = 0) := by
  simp only [eroding,Corp.eighty]
  split <;> simp_all <;> omega

def erosionReturn (x : ErosionCase) : Except String ErosionResult :=
  if erosionCase x then .ok (eroding x) else .error "Check group, categories, withholding rate and credits"

def bill (rate : Nat) (bank : Bool) : ErosionCase :=
  ⟨true,true,bank,[⟨.ordinaryDeduction,true,true,20000000,rate⟩,
                   ⟨.depreciation,false,true,10000000,0⟩],
     970000000,10000000,2100000,1000000,100000,200000,true⟩

theorem payment_and_group :
    (eroding (bill 0 false)).tax = 1640000 ∧
    (eroding (bill 1500 false)).tax = 0 ∧
    (eroding (bill 1500 true)).tax = 840000 := by decide +kernel

end TaxLaw.Alt
