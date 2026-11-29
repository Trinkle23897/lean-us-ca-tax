import TaxLaw.CellarTax
namespace TaxLaw.AlcoholLaw
open SourceReading Procedure Merchants Lean
structure Appraisal where
  soundRipeFruitJuiceOrMust : Bool
  cellarProper : Bool
  uncorrectedDefect : Bool
  measuredSolidsBps : Nat
  alcoholBps : Nat
  eligibleGrape : Bool
  liquidVolumeAndAllOtherStatutoryConditionsPassed : Bool
  amelioratedByProducer : Bool
  speciallySweetenedBaseOwnEligibleProductionAndAdditions : Bool
  spiritsAddedToSweet : Bool
  specialApprovedFormulaAndExclusiveQualifyingBase : Bool
  agriculturalNonFruitUnderRegulations : Bool
def natural (p : Appraisal) :=
  p.soundRipeFruitJuiceOrMust && p.cellarProper && !p.uncorrectedDefect && p.measuredSolidsBps≤2100
def sweetGrape (p : Appraisal) :=
 p.eligibleGrape && p.liquidVolumeAndAllOtherStatutoryConditionsPassed &&
 if p.amelioratedByProducer then p.measuredSolidsBps≤(if p.alcoholBps>1400 then 1700 else 2100)
 else (p.measuredSolidsBps≤1200 && p.alcoholBps≤1400)
def berry (p : Appraisal) :=
 !p.eligibleGrape && p.soundRipeFruitJuiceOrMust &&
 p.liquidVolumeAndAllOtherStatutoryConditionsPassed && p.measuredSolidsBps≤2100 &&
 (p.amelioratedByProducer || p.alcoholBps≤1400)
def speciallySweet (p : Appraisal) :=
 p.speciallySweetenedBaseOwnEligibleProductionAndAdditions &&
   p.measuredSolidsBps>1700 && p.alcoholBps≤1400 && !p.spiritsAddedToSweet
def standard (p : Appraisal) :=
 natural p || speciallySweet p || p.specialApprovedFormulaAndExclusiveQualifyingBase ||
 p.agriculturalNonFruitUnderRegulations
theorem high_solids (p : Appraisal) (h : p.measuredSolidsBps>2100) : natural p=false := by
 simp [natural]; omega
def lawfulMark (isStandard ordinaryNameKnown proper truthfulAdequate distinguishes : Bool) :=
 if isStandard then (if ordinaryNameKnown then proper else truthfulAdequate) else truthfulAdequate && distinguishes
def naturalProduction : Article "US:5381" :=
  ⟨onFacts natural⟩
def customary : Article "US:5382" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
   let (customaryUs,adverseRegulation,acceptedUnderAgreement,independentApproval) := q
   (customaryUs && !adverseRegulation) || acceptedUnderAgreement || independentApproval)⟩
def grape : Article "US:5383" :=
  ⟨onFacts sweetGrape⟩
def otherFruit : Article "US:5384" :=
  ⟨onFacts berry⟩
def heavilySweet : Article "US:5385" :=
  ⟨onFacts speciallySweet⟩
def special : Article "US:5386" :=
  ⟨onFacts Appraisal.specialApprovedFormulaAndExclusiveQualifyingBase⟩
def agricultural : Article "US:5387" :=
  ⟨onFacts Appraisal.agriculturalNonFruitUnderRegulations⟩
def label : Article "US:5388" :=
  ⟨onFacts (fun q : Appraisal × Bool × Bool × Bool × Bool =>
    lawfulMark (standard q.1) q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)⟩
def standardProduct : Article "US:5392" :=
  ⟨onFacts standard⟩
structure ReserveRequest where
  period : DrinkTaxes.Period
  nonindustrial : Bool
  highestPostCreditInventoryLiability : Nat
  supplementRequiredIfBonded : Nat
  permittedForm : Bool
  amountPosted : Nat
  deriving Repr,ToJson,FromJson
structure ReserveAmount where
  period : DrinkTaxes.Cadence
  noBondRequired : Bool
  ordinaryTargetDollars : Nat
  needIncludingSupplement : Nat
  adequate : Bool
  deriving Repr,ToJson,DecidableEq
def reserve (p : ReserveRequest) : Except String ReserveAmount := do
  let timing ← DrinkTaxes.calendar p.period
  let exempt := p.nonindustrial && timing.filingPeriod != DrinkTaxes.Cadence.twiceMonthly
  let x : WineBond := ⟨p.highestPostCreditInventoryLiability,exempt,p.supplementRequiredIfBonded,
           p.permittedForm,p.amountPosted⟩
  return ⟨timing.filingPeriod,exempt,wineBond p.highestPostCreditInventoryLiability,amountNeeded x,covered x⟩
def exposure (annual top : Nat) : ReserveRequest :=
  ⟨DrinkTaxes.taxDay annual 5 4,true,top,0,true,50000⟩
end TaxLaw.AlcoholLaw
