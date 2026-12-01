import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalIssuer

namespace TaxLaw.CheckFederalShareHistory
open Lean StatutoryCheck

open California (Date)
open CheckFederalIssuer

-- For nonvoting stock use the percentages of each nonvoting
-- class required by §368(c), after indirect ownership.
structure Vote where
  part : Nat
  whole : Nat
  deriving Repr, ToJson, FromJson

def Vote.valid (x : Vote) := x.whole > 0 && x.part ≤ x.whole
def atLeast80 (x : Vote) := decide (5*x.part ≥ 4*x.whole)

inductive Transfer where
  | gift | inherited | solelyConvertedWithinIssuer
  | dividend305OrRecap1244d2
  | partnerDistribution (continuousInterestFrom : Date)
  | exchange351 (voting : Vote) (nonvotingClasses : List Vote)
      (newIssuer : BusinessRecord) (gainAbsent351Cents : Nat)
  | reorganization368 (newIssuer : BusinessRecord) (gainAbsent368Cents : Nat)
  | taxableSecondary
  deriving Repr, ToJson, FromJson

def qualifiesTransfer (first : Date) : Transfer → Bool
  | .partnerDistribution d => decide (d.stamp ≤ first.stamp)
  | .exchange351 v others .. => (v::others).all atLeast80
  | .taxableSecondary => false
  | _ => true

def exemptTransfer (first : Date) : Transfer → Prop
  | .inherited | .gift | .solelyConvertedWithinIssuer | .dividend305OrRecap1244d2 | .reorganization368 .. => True
  | .partnerDistribution d => first.stamp ≥ d.stamp
  | .exchange351 voting others .. =>
      ∀ v ∈ voting::others, 100*v.part ≥ 80*v.whole
  | .taxableSecondary => False

theorem transfer_exact (d : Date) (t : Transfer) : qualifiesTransfer d t = true ↔ exemptTransfer d t := by
  have h (p : Vote) : atLeast80 p = true ↔ 100*p.part ≥ 80*p.whole := by
    simp only [atLeast80,decide_eq_true_eq]
    omega
  cases t <;> simp [qualifiesTransfer,exemptTransfer,h]

def limitTransfer : Transfer → Option Nat
  | .exchange351 _ _ b n | .reorganization368 b n => if small b then none else some n
  | _ => none

noncomputable def frozen : Transfer → Option Nat
  | .exchange351 _ _ b n | .reorganization368 b n => by
      classical
      exact if ¬smallAtDate b then some n else none
  | _ => none

-- Once a transfer caps eligible built-in gain, a later transfer
-- cannot lift, reset, or reduce that ceiling.
def firstLimitation : List Transfer → Option Nat
  | [] => none
  | t::ts => (limitTransfer t).orElse (fun _ => firstLimitation ts)

theorem first_transfer (ts : List Transfer) :
    firstLimitation ts = (ts.filterMap frozen).head? := by
  classical
  have eqn (t : Transfer) : limitTransfer t = frozen t := by
    cases t <;> simp [limitTransfer,frozen,← size_uses_issue_date] <;> grind
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases h : frozen t <;> simp [firstLimitation,List.filterMap,eqn,h,ih]

inductive Conduit where
  | partnership | sCorporation | regulatedInvestmentCompany | commonTrustFund
  deriving Repr, DecidableEq, ToJson, FromJson

structure PassThrough where
  kind : Conduit
  lastUninterruptedInterestBegan : Date
  boughtByEntity : Date
  gainUnderAcquisitionInterestCents : Nat
  deriving Repr, ToJson, FromJson

inductive Hedge where
  | identicalShort | fixedPricePut | regulatedRiskReduction | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure ShortPosition where
  kind : Hedge
  day : Date
  byTaxpayerOrRelated267or707 : Bool
  electionToRecognizeFirstDayFMV : Bool
  deriving Repr, ToJson, FromJson

def earliest (hs : List ShortPosition) := hs.foldl (fun prev h =>
  if h.kind == .other || !h.byTaxpayerOrRelated267or707 then prev
  else match prev with
    | none => some h
    | some p => if h.day.stamp < p.day.stamp then some h else some p) (none : Option ShortPosition)

structure Stock where
  issued : Issuance
  transfersInOrder : List Transfer
  passThrough : Option PassThrough
  -- §1223(13) extends the exclusion holding period, never the active
  -- business or empowerment zone test. Do not tack the holding period
  -- of property transferred under §1202(i).
  priorStockTackingStart1223 : Option Date
  positions : List ShortPosition
  daysBetweenReinvestments : Option Nat := none
  deriving Repr, ToJson, FromJson

def issueDay (q : Stock) := q.issued.corporation.date
def exclusionStart (q : Stock) := q.priorStockTackingStart1223.getD (issueDay q)

-- The first tacked date selects the percentage. Calendar days with no
-- stock between two qualifying purchases never count toward maturity.
def lostDays (q : Stock) := q.daysBetweenReinvestments.getD 0

def overYears (q : Stock) (last : Date) (n : Nat) : Bool :=
  let first := exclusionStart q
  last.stamp > first.stamp+10000*n &&
    civilDay last > civilDay (Procedure.months first (12*n)) + lostDays q

def enoughDays (q : Stock) (last : Date) (n : Nat) : Prop :=
  let first := exclusionStart q
  first.stamp + n*10000 < last.stamp ∧
    civilDay (Procedure.months first (n*12)) < civilDay last - lostDays q

theorem counted_days (q : Stock) (d : Date) (years : Nat) :
    overYears q d years = true ↔ enoughDays q d years := by
  simp [overYears,enoughDays,Nat.mul_comm]
  omega

def validTransfer (first last : Date) : Transfer → Bool
  | .partnerDistribution d => d.valid && d.stamp ≤ last.stamp
  | .exchange351 v os b _ =>
      (v::os).all Vote.valid && b.valid && first.stamp ≤ b.date.stamp && b.date.stamp ≤ last.stamp
  | .reorganization368 b _ => b.valid && first.stamp ≤ b.date.stamp && b.date.stamp ≤ last.stamp
  | _ => true

def testThrough (q : Stock) (last : Date) :=
  (q.transfersInOrder.findSome? fun t => match t with
    | .exchange351 _ _ b _ | .reorganization368 b _ =>
        if !small b && b.date.stamp < last.stamp then some b.date else none
    | _ => none).getD last

def exchangeDate : Transfer → Option Date
  | .exchange351 _ _ record _ | .reorganization368 record _ => some record.date
  | _ => none

def recordDates (x : Stock) (last : Date) :=
  let first := issueDay x
  last.valid && first.stamp ≤ last.stamp &&
  (exclusionStart x).valid && (exclusionStart x).stamp ≤ first.stamp &&
  lostDays x ≤ civilDay first - civilDay (exclusionStart x) &&
  x.transfersInOrder.all (validTransfer first last) &&
  decide (List.Pairwise (fun a b : Date => a.stamp ≤ b.stamp) (x.transfersInOrder.filterMap exchangeDate)) &&
  x.passThrough.all (fun p => p.lastUninterruptedInterestBegan.valid && p.boughtByEntity.valid &&
    first.stamp ≤ p.boughtByEntity.stamp && p.boughtByEntity.stamp ≤ last.stamp) &&
  x.positions.all (fun h => h.day.valid && h.day.stamp ≤ last.stamp)

def path (q : Stock) :=
  q.transfersInOrder.all (qualifiesTransfer (issueDay q)) &&
    q.passThrough.all (fun p => p.lastUninterruptedInterestBegan.stamp ≤ p.boughtByEntity.stamp)

def entitled (q : Stock) : Prop :=
  (∀ p, q.passThrough = some p → p.boughtByEntity.stamp ≥ p.lastUninterruptedInterestBegan.stamp) ∧
  (∀ t ∈ q.transfersInOrder, exemptTransfer (issueDay q) t)

theorem path_exact (q : Stock) : path q = true ↔ entitled q := by
  cases h : q.passThrough <;> simp [path,entitled,h,transfer_exact,and_comm]

def permittedGain (q : Stock) (profit : Nat) :=
  let exchange := (firstLimitation q.transfersInOrder).getD profit
  let holder := (q.passThrough.map PassThrough.gainUnderAcquisitionInterestCents).getD profit
  min profit (min exchange holder)

noncomputable def capitalEligible (q : Stock) (gain : Nat) :=
  let clipped := min ((q.transfersInOrder.filterMap frozen).head?.getD gain) gain
  match q.passThrough with
  | none => clipped
  | some p => if clipped > p.gainUnderAcquisitionInterestCents then p.gainUnderAcquisitionInterestCents else clipped

theorem pass_through_limit (q : Stock) (g : Nat) : permittedGain q g = capitalEligible q g := by
  simp only [permittedGain,capitalEligible,← first_transfer]
  cases q.passThrough <;> simp <;> (try split) <;> omega

-- Gain basis can exceed regular tax basis for QSBS purposes.
-- Later additions never enlarge the ten-times-basis limb.
structure BasisHistory where
  originalCents : Nat
  propertyFMVAtIssueCents : Nat
  issueBasisReductionsCents : Nat
  subsequentContributions : List (Nat × Nat)
  otherLaterIncreasesCents : Nat
  reductionsFromLaterBasesCents : Nat
  deriving Repr, ToJson, FromJson

def issueBasis (a : QSBS.Acquisition) (b : BasisHistory) :=
  let f := if a == .nonStockProperty then b.propertyFMVAtIssueCents else 0
  max b.originalCents f - b.issueBasisReductionsCents

def qualifiedBasis (a : QSBS.Acquisition) (b : BasisHistory) :=
  issueBasis a b + b.otherLaterIncreasesCents +
    (b.subsequentContributions.map (fun p => max p.1 p.2)).sum - b.reductionsFromLaterBasesCents

def trueBasis (b : BasisHistory) :=
  b.originalCents - b.issueBasisReductionsCents + b.otherLaterIncreasesCents +
    (b.subsequentContributions.map Prod.fst).sum - b.reductionsFromLaterBasesCents

def basisOK (b : BasisHistory) :=
  b.issueBasisReductionsCents ≤ b.originalCents &&
  b.reductionsFromLaterBasesCents ≤ b.otherLaterIncreasesCents + (b.subsequentContributions.map Prod.fst).sum

theorem later_floor (a : QSBS.Acquisition) (b : BasisHistory) :
    trueBasis b ≤ qualifiedBasis a b := by
  have h (xs : List (Nat × Nat)) : (xs.map Prod.fst).sum ≤ (xs.map (fun p => max p.1 p.2)).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons,List.sum_cons]; omega
  have := h b.subsequentContributions
  simp only [qualifiedBasis,trueBasis,issueBasis]
  omega

end TaxLaw.CheckFederalShareHistory
