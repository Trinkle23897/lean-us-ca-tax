import TaxLaw.TaxCorrection
namespace TaxLaw.Elections
open Lean SourceReading
open California (Date)
open Markets (Fraction)

-- The revised low-income definition applies only to areas
-- designated after July 4, 2025. Do NOT retest 2018 designations.
structure Community where
  designated : Date
  recognizedLegacyDesignation : Bool
  localFamilyMedian : Nat
  metropolitanOrStateReference : Nat
  poverty : Fraction
  nominatedCertifiedAndUnderStateCap : Bool
def lowIncomeNew (x : Community) :=
  let m := x.metropolitanOrStateReference
  m > 0 && (10*x.localFamilyMedian ≤ 7*m ||
    (x.poverty.valid && 5*x.poverty.owned ≥ x.poverty.total && 4*x.localFamilyMedian ≤ 5*m))
def newZoneEligible (c : Community) :=
  if c.designated.stamp ≤ 20250704 then c.recognizedLegacyDesignation
  else c.nominatedCertifiedAndUnderStateCap && lowIncomeNew c
def zone : Article "US:1400Z–1" :=
  ⟨direct (fun c : Community => c.designated.valid) newZoneEligible⟩
def fundProperty (j d : Fraction) :=
  j.valid && d.valid && 5*(j.owned*d.total+d.owned*j.total) ≥ 9*j.total*d.total
def improved (verifiedRuralRuleAfterChange : Bool) (basis additionsQualifying30Months : Nat) :=
  if verifiedRuralRuleAfterChange then decide (2*additionsQualifying30Months > basis)
  else decide (additionsQualifying30Months > basis)
theorem strict_half (b : Nat) : improved true (2*b) b = false := by simp [improved]
theorem assets_not_dollar_weighted :
    fundProperty ⟨800,1000⟩ ⟨10,10⟩ = true ∧ fundProperty ⟨79,100⟩ ⟨10000,10000⟩ = false :=
  by decide +kernel

structure ZoneSale where
  realized : Date
  invested : Date
  benefitAppliesToThisEligibleGain : Bool
  relatedAfterTwentySubstitution : Bool
  priorElectionOnGain : Bool
  elect : Bool
  netGain : Nat
  subscribed : Nat
  longTermGain : Bool
  deriving Repr, ToJson, FromJson
def eligibleDeferral (p : ZoneSale) :=
  p.benefitAppliesToThisEligibleGain && !p.relatedAfterTwentySubstitution &&
  !p.priorElectionOnGain && p.elect && p.realized.valid && p.invested.valid &&
  p.realized.year ≥ 2018 && p.invested.year ≤ 2026 &&
  civilDay p.realized ≤ civilDay p.invested && civilDay p.invested < civilDay p.realized+180
def deferred (p : ZoneSale) := if eligibleDeferral p then min p.netGain p.subscribed else 0
def deferredZone : Article "US:1400Z–2" :=
  ⟨direct eligibleDeferral (fun p =>
      (deferred p,p.netGain-deferred p,p.subscribed-deferred p))⟩
def inclusionDate (sold : Option Date) : Date :=
  match sold with
  | some d => if d.stamp < 20261231 then d else ⟨2026,12,31⟩
  | none => ⟨2026,12,31⟩
def uplift (basisPurchase : Nat) (heldFullYears : Nat) :=
  Markets.percentDollars basisPurchase (if heldFullYears ≥ 7 then 15 else if heldFullYears ≥ 5 then 10 else 0)
structure IncludedZone where
  previousBasis : Nat
  originalGainNow : Nat
  stepUpForIncluded : Nat
  postBasis : Nat
  subsequentProfit : Int
  deriving Repr, ToJson, DecidableEq
def includeZone (original capitalAlreadyIncluded value : Nat) (sale : Bool) : IncludedZone :=
  let income := min original value-capitalAlreadyIncluded
  let new := capitalAlreadyIncluded+income
  ⟨capitalAlreadyIncluded,income,income,new,if sale then (value:Int)-new else 0⟩

theorem separate_cash (q : ZoneSale) :
    q.netGain-deferred q + deferred q = q.netGain ∧
    q.subscribed-deferred q + deferred q = q.subscribed := by
  unfold deferred; split <;> omega
theorem previous_exclusion (gain basis current : Nat) :
    let s := includeZone gain basis current true
    (s.originalGainNow:Int)+s.subsequentProfit = (current:Int)-basis := by
  simp only [includeZone,↓reduceIte]; omega
end TaxLaw.Elections
