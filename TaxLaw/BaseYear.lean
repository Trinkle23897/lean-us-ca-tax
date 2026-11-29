import TaxLaw.SourceReading
import TaxLaw.Assessment

namespace TaxLaw.BaseYear
open SourceReading Lean
/-! §§50-52, 71, 110.1. Full cash values after §110 appraisal,
    including any market decline, are supplied for the relevant date.
    Values in cents. New construction is confined to the changed part. -/

inductive Event where
  | purchaseOrChange | progressAtLien | completion
  deriving DecidableEq, Repr

structure Change where
  post1975Lien : Bool
  event : Event
  date : Nat
  nextLien : Nat
  fullChanged : Nat
  restBase : Nat

structure Entry where
  roll : Nat
  assessChanged : Nat
  newBaseForPart : Option Nat
  unaffected : Nat
  reappraiseProgressNextLienIfIncomplete : Bool
  deriving DecidableEq

def temporary (c : Change) := c.event == .progressAtLien
def inProgress (c : Change) : Entry := ⟨c.date,c.fullChanged,none,c.restBase,true⟩
def established (c : Change) : Entry := ⟨c.nextLien,c.fullChanged,some c.fullChanged,c.restBase,false⟩
def enter (c : Change) := if temporary c then inProgress c else established c

theorem progress_no_base (c : Change) :
    (enter c).unaffected = c.restBase ∧
    ((enter c).newBaseForPart = none ↔ c.event = .progressAtLien) := by
  unfold enter inProgress established temporary; grind

def enterRoll : Article "CA:50" :=
  ⟨checked (·.post1975Lien) temporary established inProgress enter (fun _ _ => rfl)⟩

def construction : Article "CA:71" :=
  ⟨checked (fun c => c.event != .purchaseOrChange) temporary established inProgress enter (fun _ _ => rfl)⟩

inductive CPI where
  | april2212 | december | october
  deriving DecidableEq, Repr

-- The text says "after January 1, 1985" and "prior to January
-- 1, 1985". Do not fill that isolated date by inference.
def series (start : Nat) : Option CPI :=
  if start < 19850101 then some .april2212
  else if start = 19850101 then none
  else if start < 19980101 then some .december else some .october

-- Integral, equally scaled CCPI (all items) observations. A multiplier
-- of 100000 denotes 1.00. December/October: nearest 0.001 percentage
-- point before applying the ceiling. For pre-1985 keep an exact ratio.
structure Annual where
  assessmentBegan : Nat
  fiscalSeries : CPI
  prior : Nat
  current : Nat

def multiplier (x : Annual) : Option (Nat × Nat) :=
  if x.prior = 0 || series x.assessmentBegan != some x.fiscalSeries then none
  else if x.fiscalSeries = .april2212 then
    some (min (102*x.prior) (100*x.current),100*x.prior)
  else some (min 102000 ((200000*x.current+x.prior)/(2*x.prior)),100000)

theorem inflation_ceiling (x : Annual) (a b : Nat) (ok : multiplier x = some (a,b)) :
    0 < b ∧ 100*a ≤ 102*b := by
  unfold multiplier at ok; split at ok
  · contradiction
  · split at ok <;> simp_all <;> omega

def inflate (amount : Nat) (y : Annual) : Option Nat := do
  let (n,d) ← multiplier y
  return (amount*n + d/2)/d

-- Annual index history, chronological, complete and independently
-- chosen. Rounds to the nearest cent at each annual step.
def compound (base : Nat) (ys : List Annual) := ys.foldlM inflate base

theorem from_the_base (b market : Nat) :
    (inflate (100*b) ⟨20250701,.october,335150,343575⟩).map (min (100*market)) =
      some (California.Property.assessedCents (.continuing b 0) market) := by
  simp [inflate,multiplier,series,California.Property.assessedCents,California.Property.factoredCents]
  omega

structure Part where
  factored : Nat
  fullCash : Nat
  removedOrDestroyedFactored : Nat

def separately (p : Part) := min (p.factored-p.removedOrDestroyedFactored) p.fullCash

structure UnitCase where
  typicallyTradedAsUnitOrSeparatelyAppraised : Bool
  laterLien : Bool
  land : Part
  improvements : Part
  calamity : Bool
  countyOrdinance170 : Bool
  assessed170 : Option Nat
  voluntaryRemoval : Bool
  priorDeclinePending : Bool

structure Evaluation where
  value : Nat
  replacementBaseUntilRepairOrReset : Option Nat
  reappraiseNow : Bool
  againNextLien : Bool
  appealRequired : Bool
  deriving DecidableEq

def normal (s : UnitCase) : Evaluation :=
  let b := s.land.factored+s.improvements.factored
  let m := s.land.fullCash+s.improvements.fullCash
  ⟨min b m,none,s.priorDeclinePending,m < b || (s.priorDeclinePending && m = b),false⟩

def disasterOrRemoval (s : UnitCase) := s.calamity || s.voluntaryRemoval

def modified (s : UnitCase) : Option Evaluation :=
  if s.calamity && s.countyOrdinance170 then
    if s.voluntaryRemoval then none
    else s.assessed170.map (fun n => ⟨n,none,false,false,false⟩)
  else
    let v := separately s.land + separately s.improvements
    some ⟨v,some v,false,false,false⟩

def taxable (s : UnitCase) : Option Evaluation :=
  if disasterOrRemoval s then modified s else some (normal s)

theorem annual_review (s : UnitCase) (r : s.priorDeclinePending) :
    (normal s).reappraiseNow ∧ (normal s).appealRequired = false ∧
      ((normal s).againNextLien = false ↔
        s.land.factored + s.improvements.factored < s.land.fullCash + s.improvements.fullCash) := by
  simp [normal,r]; omega

theorem separate_limits (s : UnitCase) :
    separately s.land + separately s.improvements ≤ (normal s).value := by
  unfold separately normal; simp only; omega

def valuation : Article "CA:51" :=
  ⟨checked (fun s => s.typicallyTradedAsUnitOrSeparatelyAppraised && s.laterLien)
    disasterOrRemoval (fun s => some (normal s)) modified taxable (fun _ _ => rfl)⟩

inductive Restricted where
  | constitution8 | timber3j | golf10 | constitution11

inductive Method where
  | articles421and439 | article431 | constitutional10 | constitutional11

def exceptionMethod : Restricted → Method
  | .constitution8 => .articles421and439
  | .timber3j => .article431
  | .golf10 => .constitutional10
  | .constitution11 => .constitutional11

def specialValue : Article "CA:52" := ⟨direct (fun _ => true) exceptionMethod⟩

-- Historical provisions of §110.1(c)-(e) have consequences only for
-- the 1975 base. Escaped taxation differs from underassessment.
structure Original where
  valueOn1975Roll : Nat
  actualBase1975 : Nat
  periodic405point5 : Bool
  differentFrom1974 : Bool
  assessorRebuttal : Bool
  escaped1975 : Bool
  countyPopulation : Nat
  extensionResolution : Bool
  determinationStamp : Nat

inductive OriginalResult where
  | fixed (amount : Nat)
  | escapedUse1975ComparableEvidenceIndexAndAddOnDiscovery (amount : Nat)
  | fixOnRollBeingPreparedNoEscape (amount : Nat) (alsoAllowedOnCurrent : Bool)
  | noAuthorityToReviseHere
  deriving DecidableEq

def reappraised (s : Original) := s.periodic405point5 || (s.differentFrom1974 && !s.assessorRebuttal)
def revisionLimit (s : Original) := if s.countyPopulation > 4000000 && s.extensionResolution
  then 19810630 else 19800630

def historical (s : Original) : OriginalResult :=
  if s.escaped1975 then .escapedUse1975ComparableEvidenceIndexAndAddOnDiscovery s.actualBase1975
  else if reappraised s || s.valueOn1975Roll = s.actualBase1975 then .fixed s.valueOn1975Roll
  else if s.determinationStamp ≤ revisionLimit s then
    .fixOnRollBeingPreparedNoEscape s.actualBase1975 (s.determinationStamp%10000 != 630)
  else .noAuthorityToReviseHere

inductive FullCash where
  | remained (base : Original)
  | changed (valueAsOfEvent : Change)
  | later (determined : Nat) (indices : List Annual)

inductive Basis where
  | original (v : OriginalResult) | posted (c : Entry) | updated (v : Option Nat)

def atDate : FullCash → Basis
  | .remained x => .original (historical x)
  | .changed x => .posted (enter x)
  | .later b ys => .updated (compound b ys)

def fullCash : Article "CA:110.1" := ⟨direct (fun _ => true) atDate⟩

theorem escaped_review (s : Original) (h : s.escaped1975) :
    historical s = .escapedUse1975ComparableEvidenceIndexAndAddOnDiscovery s.actualBase1975 := by
  simp [historical,h]

-- RTC §51.5. Four years run from July 1 of the §118 assessment
-- year, not from discovery. The standard concerns the clerical
-- defect only. The assessor's original intent must be evidenced.
inductive Defect where
  | valueJudgment | nonjudgmentOmission
  | taxpayerFraudConcealmentMisstatementOrMissingRequiredInformation
  | mechanicalWithoutJudgment (unintendedValueShown : Bool)
  deriving Repr, DecidableEq

structure Review where
  under110point1a2 : Bool
  error : Defect
  establishedFY : Nat
  discoveryFY : Nat
  correctedOrEnrolledOnCurrentOrPrepared : Nat
  preponderance : Bool
  clearConvincingIncludingOfficePapers : Bool
  original : Nat
  corrected : Nat

inductive Authority where
  | requiredIn (assessmentYear : Nat) | permitted | tooLate | evidenceMissing
  deriving DecidableEq

def tooLate (x : Review) : Bool := (x.establishedFY+4)*10000+701 < x.correctedOrEnrolledOnCurrentOrPrepared

def power (x : Review) : Authority :=
  match x.error with
  | .valueJudgment => if tooLate x then .tooLate else .permitted
  | .mechanicalWithoutJudgment shown =>
    if shown && (if tooLate x then x.clearConvincingIncludingOfficePapers
                 else x.preponderance || x.clearConvincingIncludingOfficePapers)
    then .requiredIn x.discoveryFY else .evidenceMissing
  | _ => .requiredIn x.discoveryFY

inductive Remedy where
  | cancellationOrRefund | escapeAssessment | none
  deriving DecidableEq

def remedyIfCorrected (x : Review) : Remedy :=
  match power x with
  | .permitted | .requiredIn _ =>
    if x.original < x.corrected then .escapeAssessment
    else if x.original > x.corrected then .cancellationOrRefund else .none
  | _ => .none

theorem judgment_deadline (x : Review) (judgment : x.error = .valueJudgment) (old : tooLate x) :
    power x = .tooLate ∧ remedyIfCorrected x = .none := by simp [power,judgment,remedyIfCorrected,old]

theorem old_clerical (x : Review) (c : x.error = .mechanicalWithoutJudgment true) (old : tooLate x) :
    power x = .requiredIn x.discoveryFY ↔ x.clearConvincingIncludingOfficePapers := by
  unfold power; simp [c,old]

def correction : Article "CA:51.5" :=
  ⟨direct (·.under110point1a2) (fun x => (power x,remedyIfCorrected x))⟩

structure Crop where
  fruitNutOrVineExemptXIII3i : Bool
  replacementVinesSameParcel : Bool
  removedAgeYears : Nat
  solelyPhylloxeraOrPierces : Bool
  consultedAndOrdinance : Bool
  agriculturalCommissionerCertifiedInWriting : Bool
  greaterDensity : Bool
  firstTaxableLienFullCash : Nat
  removedIndexedToFirstForEquivalent : Nat
  extraNonEquivalentFullCash : Nat

def replacements (x : Crop) :=
  x.replacementVinesSameParcel && x.removedAgeYears < 15 && x.solelyPhylloxeraOrPierces &&
  x.consultedAndOrdinance && x.agriculturalCommissionerCertifiedInWriting

def replaced (x : Crop) :=
  x.removedIndexedToFirstForEquivalent + if x.greaterDensity then x.extraNonEquivalentFullCash else 0

def planted (x : Crop) :=
  if replacements x then replaced x else x.firstTaxableLienFullCash

theorem replaced_limit (x : Crop) :
    (x.removedAgeYears ≥ 15 → planted x = x.firstTaxableLienFullCash) ∧
    (replacements x → x.greaterDensity → planted x - x.extraNonEquivalentFullCash = x.removedIndexedToFirstForEquivalent) := by
  unfold planted replaced replacements; grind

def orchards : Article "CA:53" :=
  ⟨checked (·.fruitNutOrVineExemptXIII3i) replacements (·.firstTaxableLienFullCash) replaced planted
    (fun _ _ => rfl)⟩

end TaxLaw.BaseYear
