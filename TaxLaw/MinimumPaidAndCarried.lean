import TaxLaw.TentativeWithGainCeiling

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

structure CreditYears53 where
  began : Nat
  files : MinimumLaw.PriorYears
  codeSection : Nat := 56
  subsection : String := "b"
  item : Nat := 3
  deriving Repr, ToJson, FromJson

def chooseCredit53 (p : CreditYears53) :=
  let x := p.files
  let r := MinimumLaw.creditRule none x
  Minimum.credit (Minimum.balance r p.began x.history.years)
    (min x.limitFromOtherRules (MinimumLaw.usable r x.history))

def minimumRows53 (p : CreditYears53) : List EstimateLine :=
  let x := p.files
  let h := x.history
  let r := MinimumLaw.creditRule none x
  let years := h.years.filter (fun y => Minimum.since r ≤ y.began && y.began < p.began)
  let imposed := (years.map Minimum.Year.imposed).sum
  let hypothetic := (years.map Minimum.Year.hypothetical).sum
  let used := (years.map Minimum.Year.allowable).sum
  let adj := Minimum.adjusted r imposed hypothetic
  let ok := MinimumLaw.creditFacts none x && Minimum.since r ≤ p.began
  let person := ok && !h.corporation
  let co := ok && h.corporation
  let exclusion := Minimum.exclusion p.codeSection p.subsection p.item
  let v := chooseCredit53 p
  let m := baseLine ok
  let cor := baseLine co imposed
  let only := fun a => taxUnless a (!exclusion) "Recompute using this exclusion item."
  [m v.allowed ++ m v.remaining ++ missingEstimate (!ok) "Verify the year ledger and credit classification.",
   m v.starting,signedLine ok adj,m used,m (MinimumLaw.usable r h),
   m (h.regular + (if co then h.sec59A else 0) - MinimumLaw.priorAmount r h),m h.tentative,
   signedLine ok adj,m imposed,signedLine person adj,baseLine person imposed,
   baseLine person hypothetic,only person,only (person && p.codeSection==56),only (person && p.codeSection==57),
   cor,taxLine co "No exclusion-only subtraction.",cor,m h.tentative,cor,
   numbers co (Minimum.since r),baseLine co h.sec59A]

theorem available_credit_is_conserved (x : CreditYears53) :
    (chooseCredit53 x).allowed + (chooseCredit53 x).remaining =
      (Minimum.balance (MinimumLaw.creditRule none x.files) x.began x.files.history.years).toNat := by
  unfold chooseCredit53 Minimum.credit
  dsimp
  omega

/-- Unrestricted statutory-option shares. No commissions, investment election,
    other adjustments, AMT loss carryover or competing credits. -/
def saleIn26 :=
  ISO.dispose (ISO.qualifies ⟨2023,1,1⟩ ⟨2025,1,2⟩ ⟨2026,2,2⟩)
    true false 50000 500000 550000

def saleMinimum26 : MinimumComputation :=
  let old := stockExercise55 2026
  let gain := saleIn26.gain.toNat
  let mid := min gain ((capitalThresholds55 true (.living .single)).2-183900)
  let x : MinimumPerson55 :=
    {filer := .living .single, ordinaryTaxBase := 183900+gain,
     adjustment56 := 16100+saleIn26.amtGain-saleIn26.gain,
     adjustedGain := saleIn26.amtGain.toNat, gainAfterAlternativeAdjustments := saleIn26.amtGain.toNat,
     usedZeroBracket := 183900, usedFifteenBracket := 183900}
  {old with personal := x,
            regular26WithoutAveraging := old.regular26WithoutAveraging + (15*mid+20*(gain-mid)+50)/100}

def saleCredit26 : CreditYears53 :=
  let prior := stockExercise55 2025
  let hypothetic := {prior with personal := {prior.personal with adjustment56 := 15750}}
  let y := bill55 saleMinimum26
  let ledger := [Minimum.Year.mk 2025 (bill55 prior).additionalTax (bill55 hypothetic).additionalTax 0]
  let files : MinimumLaw.PriorYears :=
    ⟨⟨false,ledger,[],y.comparativeRegular,0,y.tentative⟩,true,y.comparativeRegular⟩
  {began := 2026,files := files}

theorem exercise_alternative_sale_credit :
    (saleIn26.qualified,saleIn26.gain,saleIn26.amtGain) = (true,500000,0) ∧
    (bill55 saleMinimum26).additionalTax = 0 ∧
    let c := chooseCredit53 saleCredit26
    (c.starting,c.allowed,c.remaining) = (134639,90080,44559) := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
