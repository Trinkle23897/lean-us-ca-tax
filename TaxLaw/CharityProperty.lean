import TaxLaw.Donee

namespace TaxLaw.Charity
open Lean

def qualifiedStock (quoted longTermAtGain : Bool) (value priorDonorAndFamily outstanding : Nat) :=
  if quoted && longTermAtGain then min value (outstanding/10 - priorDonorAndFamily) else 0

theorem family_stock (q g : Bool) (v family all : Nat) :
    qualifiedStock q g v family all ≤ v ∧
    (all/10 ≤ family → qualifiedStock q g v family all = 0) := by
  unfold qualifiedStock; split <;> omega

/-- Values of whole gifts after valuation, basis allocation and any
    recapture classification. No bargain sale or retained benefit. -/
def reduce (value nonLongGain longGain : Nat) (reduceBoth : Bool) :=
  value - nonLongGain - if reduceBoth then longGain else 0

def stateCorporationProperty (fmv basis : Nat) := min fmv basis

theorem appraisal_is_not_basis (value basis : Nat) :
    stateCorporationProperty value basis = value - (value-basis) ∧
    reduce value 0 (value-basis) true = stateCorporationProperty value basis := by
  simp [stateCorporationProperty,reduce]; omega

def certification (writtenUnderPerjuryByOfficer relatedUseDescribed impossibilityExplained : Bool) :=
  writtenUnderPerjuryByOfficer && (relatedUseDescribed || impossibilityExplained)

def recapture (applicableTangible afterYearBeforeLastDayOfThreeYears certified : Bool)
    (used basis : Nat) :=
  if applicableTangible && afterYearBeforeLastDayOfThreeYears && !certified then used-basis else 0

theorem recapture_bar (t timed yes : Bool) (n b : Nat) :
    (0 < recapture t timed yes n b ↔ t = true ∧ timed = true ∧ yes = false ∧ b < n) := by
  unfold recapture; split <;> simp_all <;> omega

/-- §170(e)(3),(4); RTC §§24357.8,.9 for their historical periods. 'value' is after independently
    required ordinary-recapture reductions. Enhanced amount in half
    dollars preserves the one-half increment without premature rounding. -/
def enhancedTwice (value basis : Nat) := min (2*value) (min (value+basis) (4*basis))

theorem enhancement (value basis : Nat) (h : basis ≤ value) :
    2*basis ≤ enhancedTwice value basis ∧ enhancedTwice value basis ≤ 4*basis ∧
    (value ≥ 3*basis → enhancedTwice value basis = 4*basis) := by
  unfold enhancedTwice; omega

inductive Asset where
  | cash (netGift : Nat)
  | ordinary (fairValue federalBasis stateBasis : Nat)
  | shares (acquired : California.Date) (fairValue federalBasis stateBasis : Nat)
      (readilyQuoted : Bool) (familyPreviouslyDonated corporationOutstanding : Nat)
  /-- A complete, qualified gift at FMV of appreciated long-term land
      to a public organization. §170(h) is independently determined. -/
  | conservation (fairValue federalBasis stateBasis : Nat) (qualifiedFarmer100 : Bool)
  deriving Repr, ToJson, FromJson

def fair : Asset → Nat
  | .cash d | .ordinary d .. | .shares _ d .. | .conservation d .. => d

def basis (ca : Bool) : Asset → Nat
  | .cash d => d
  | .ordinary _ u c | .shares _ _ u c .. | .conservation _ u c _ => if ca then c else u

def isMoney : Asset → Bool | .cash .. => true | _ => false
def market : Asset → Bool | .shares _ _ _ _ yes .. => yes | _ => false

def appreciated (ca : Bool) (date : California.Date) (a : Asset) := basis ca a < fair a && match a with
  | .shares origin .. => date.stamp > (ISO.afterMonths origin 12).stamp
  | .conservation .. => true
  | _ => false

structure Gift where
  key : Nat
  date : California.Date
  recipient : Organization
  group : Classification
  forUse : Bool
  donorFund : Bool
  nonIntegratedIII : Bool
  item : Asset
  /-- Same group id for all similar items given to all donees. -/
  similar : Nat
  descriptionAndReturnDetails : Bool
  qualifiedAppraisalObtainedAndReported : Bool
  qualifiedAppraisalAttached : Bool
  federal : Proofs
  california : Proofs
  otherPrerequisitesVerified : Bool
  deriving Repr, ToJson, FromJson

/-- Homogeneous stock only. Compute FMV within the private-foundation
    ceiling and adjusted basis for the balance, prorated once by value. -/
def qualifiedPart (ca : Bool) (p : Gift) :=
  match p.item with
  | .shares _ v _ _ q prev all => qualifiedStock q (appreciated ca p.date p.item) v prev all
  | _ => 0

def value (ca corporate elect : Bool) (p : Gift) : Nat :=
  let v := fair p.item
  let deductedBasis := min v (basis ca p.item)
  if ca && corporate then deductedBasis
  else if !appreciated ca p.date p.item || elect then deductedBasis
  else if p.group == .otherPrivateFoundation then
    let k := qualifiedPart ca p
    deductedBasis + ((v-deductedBasis)*k + v/2)/v
  else v

def rowFor (ca basisElection : Bool) (p : Gift) : Limit :=
  if let .conservation _ _ _ farmer := p.item then
    if ca then .capital30 else if farmer then .conservation100 else .conservation50
  else if major ca p.forUse p.group then
    if !ca && isMoney p.item then .cash60
    else if appreciated ca p.date p.item && !basisElection then .capital30 else .public50
  else if appreciated ca p.date p.item then .capital20 else .other30

theorem cash_rows (p : Gift) (cash : Nat) (x : p.item = .cash cash)
    (publicUS : major false p.forUse p.group)
    (publicCA : major true p.forUse p.group) :
    rowFor false false p = .cash60 ∧ rowFor true false p = .public50 := by
  simp [rowFor,publicUS,publicCA,x,appreciated,isMoney]

def recipientCategory (p : Gift) : Bool :=
  match p.recipient with
  | .government _ => p.group == .governmental
  | .chartered501c19 => p.group == .charteredVeterans
  | .charity .. => p.group != .governmental && p.group != .charteredVeterans
  | _ => p.group == .other

def proofDates (d : California.Date) (e : Proofs) :=
  e.filed.valid && e.dueIncludingExtension.valid &&
    e.filed.year ≥ 2026 && e.dueIncludingExtension.year ≥ 2026 &&
    !e.received.any (fun r => !r.valid || r.stamp < d.stamp)

def valid (p : Gift) : Bool :=
  p.otherPrerequisitesVerified && p.date.valid2025 && recipientCategory p &&
    proofDates p.date p.federal && proofDates p.date p.california && match p.item with
  | .shares k v _ _ quoted prior all =>
    k.valid && k.stamp ≤ p.date.stamp &&
    (p.group != .otherPrivateFoundation || !quoted || (v > 0 && v ≤ all && prior ≤ all))
  | .conservation v ub cb _ =>
    major true p.forUse p.group && !p.donorFund && ub < v && cb < v
  | _ => true

def recordsSufficient (ca corporate : Bool) (p : Gift) :=
  donee ca corporate p.recipient &&
    substantiated ca (isMoney p.item) p.donorFund (sponsor p.recipient p.nonIntegratedIII)
      (fair p.item) p.federal p.california

structure PropertySchedule where
  reports8283 : Bool
  reasonableCauseAccepted : Bool
  reducesAllCapital : Bool
  deriving Repr, ToJson, FromJson

def counted (ca corporate : Bool) (e : PropertySchedule) (p : Gift) :=
  if recordsSufficient ca corporate p then value ca corporate e.reducesAllCapital p else 0

def checkedGroup (ca corporate specialC : Bool) (e : PropertySchedule) (gifts : List Gift) : Bool :=
  let props := gifts.filter (fun p => !isMoney p.item && counted ca corporate e p > 0)
  let sum := fun xs : List Gift => (xs.map (counted ca corporate e)).sum
  (!requires8283 specialC (sum props) || e.reports8283 || e.reasonableCauseAccepted) &&
    props.all (fun p =>
      let total := sum (props.filter (fun t => t.similar == p.similar))
      requiredAppraisal ⟨total,e.reasonableCauseAccepted,specialC,p.descriptionAndReturnDetails,
        market p.item,p.qualifiedAppraisalObtainedAndReported,p.qualifiedAppraisalAttached⟩)

def groups (ca : Bool) (e : PropertySchedule) (gifts : List Gift) :=
  vector (fun k => (gifts.map (fun p => if rowFor ca e.reducesAllCapital p = k
    then counted ca false e p else 0)).sum)

def rejected (ca corporate : Bool) (gs : List Gift) :=
  (gs.filter (fun p => !recordsSufficient ca corporate p)).map Gift.key

end TaxLaw.Charity
