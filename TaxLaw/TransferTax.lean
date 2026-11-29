import TaxLaw.GSTRatio

namespace TaxLaw.GST
open Lean SourceReading
/-! §§2602–3, 2621–4, 2641. Dollar taxable amounts, rate in
    millionths, tax in cents. A distribution of additional tax
    actually paid by a trust is a distinct item under §2621(b). -/

inductive Payer where
  | recipient | trustee | transferor
  deriving DecidableEq, Repr, ToJson

def payer : Event → Payer
  | .distribution => .recipient
  | .termination | .directTrust => .trustee
  | .directOther => .transferor

structure Obligation where
  payer : Payer
  chargeToTransferredProperty : Bool
  transfereeLiensSubjectTo2661 : Bool
  deriving DecidableEq, Repr, ToJson

def responsible (e : Event) (instrumentSpecificallyRedirectsCh13 : Bool) : Obligation :=
  ⟨payer e,!instrumentSpecificallyRedirectsCh13,true⟩

theorem direction_not_payer (e : Event) (override : Bool) :
    (responsible e override).payer = (responsible e false).payer ∧
    (responsible e override).chargeToTransferredProperty = !override := ⟨rfl,rfl⟩

def liability : Article "US:2603" :=
  ⟨direct (fun _ => true) (fun x : Event × Bool => responsible x.1 x.2)⟩

def charge (taxableDollars ratePPM : Nat) := California.ppm (100*taxableDollars) ratePPM

def amount : Article "US:2602" :=
  ⟨direct (fun _ => true) (fun x : Nat × Nat => charge x.1 x.2)⟩

-- Max Federal §2001 rate at these 2025 events is 40%.
def rate (f : Fraction) := 400*inclusion f
def marginal : Article "US:2641" := ⟨direct (fun _ => true) rate⟩

theorem maximum_rate (f : Fraction) : rate f ≤ 400000 := by unfold rate inclusion; omega

theorem zero_rate (amount : Nat) (f : Fraction) (h : inclusion f = 0) :
    charge amount (rate f) = 0 := by simp [charge,rate,h,California.ppm]

structure Value where
  event : Event
  atTransfer : Nat
  consideration : Nat
  grossEstateValueIncluding2032or2032A : Option Nat
  allSimultaneousDeathTerminationsElect2032 : Option Nat
  deriving Repr, ToJson, FromJson

def electedValue (v : Value) : Option Nat :=
  if isDirect v.event then v.grossEstateValueIncluding2032or2032A
  else if v.event = .termination then v.allSimultaneousDeathTerminationsElect2032
  else none

def appraise (v : Value) := (electedValue v).getD v.atTransfer - v.consideration

theorem net_of_price (v : Value) :
    Rules.Clauses True ((electedValue v).isSome) 0
      (v.atTransfer-v.consideration) ((electedValue v).getD 0 - v.consideration) (appraise v) := by
  unfold Rules.Clauses appraise; cases electedValue v <;> simp

def valuation : Article "US:2624" :=
  ⟨checked (fun _ => true) (fun v => (electedValue v).isSome)
    (fun v => v.atTransfer-v.consideration) (fun v => (electedValue v).getD 0 - v.consideration)
    appraise (by intro x _; unfold appraise; cases electedValue x <;> simp)⟩

structure Base where
  property : Value
  recipientExpenseDeterminationCollectionRefund : Nat
  taxPaidByTrustOnDistribution : Nat
  attributableDeductionsSimilarTo2053 : Nat
  deriving Repr, ToJson, FromJson

def taxable (b : Base) : Nat :=
  let v := appraise b.property
  match b.property.event with
  | .distribution => v - b.recipientExpenseDeterminationCollectionRefund
  | .termination => v - b.attributableDeductionsSimilarTo2053
  | _ => v

def newDistribution (b : Base) :=
  if b.property.event = .distribution then b.taxPaidByTrustOnDistribution else 0

theorem distinct_amounts (b : Base) :
    (isDirect b.property.event → taxable b = appraise b.property ∧ newDistribution b = 0) ∧
    (b.property.event = .termination → taxable b = appraise b.property - b.attributableDeductionsSimilarTo2053) ∧
    (b.property.event = .distribution → taxable b = appraise b.property - b.recipientExpenseDeterminationCollectionRefund ∧
      newDistribution b = b.taxPaidByTrustOnDistribution) := by
  cases h : b.property.event <;> simp [isDirect,taxable,newDistribution,h]

def distributionAmount : Article "US:2621" :=
  ⟨direct (fun b => b.property.event == .distribution) (fun b => (taxable b,newDistribution b))⟩
def terminationAmount : Article "US:2622" :=
  ⟨direct (fun b => b.property.event == .termination) taxable⟩
def skipAmount : Article "US:2623" := ⟨direct (fun b => isDirect b.property.event) taxable⟩

-- §2653. Highest is the SMALLEST number here. This assignment does
-- not relabel relatives under §2651. Absence of an interest needs
-- special analysis under regulations, not a default generation.
def transferorAfter : List Int → Option Int
  | [] => none
  | x::xs => some (xs.foldl min x - 1)

structure Multiple where
  gstAndHeldInTrustImmediately : Bool
  levelOfEachHolder : List Int
  originalApplicable : Fraction
  taxBorneByTrust : Bool
  transferToAnotherTrust : Bool
  distributionAmount : Nat

inductive Treatment where
  | unchanged (f : Fraction) | adjustForTaxUnderRegulations
  | allocatedToPourOver (numerator denominator : Nat)

def pourAmount (f : Fraction) (n : Nat) : Nat × Nat :=
  if f.adjustedValue = 0 then (n,1) else (n*min f.exempt f.adjustedValue,f.adjustedValue)

def multiple (x : Multiple) :=
  let k := transferorAfter x.levelOfEachHolder
  let r := if x.transferToAnotherTrust then
      let (n,d) := pourAmount x.originalApplicable x.distributionAmount
      Treatment.allocatedToPourOver n d
    else if x.taxBorneByTrust then .adjustForTaxUnderRegulations else .unchanged x.originalApplicable
  (k,r)

theorem normal_multiple (x : Multiple) (one : x.transferToAnotherTrust = false)
    (tax : x.taxBorneByTrust = false) : (multiple x).2 = .unchanged x.originalApplicable := by
  simp [multiple,one,tax]

def multipleSkips : Article "US:2653" := ⟨direct (·.gstAndHeldInTrustImmediately) multiple⟩

-- §2654. §1015 adjustment comes first. Do not cap a higher
-- pre-existing basis downwards. Special §1014-type adjustments
-- can be negative. Keep exact signed thousandths.
structure Basis where
  beforeGSTafter1015 : Nat
  fmv : Nat
  gstAttributableToAppreciationBeforeTransfer : Nat
  simultaneousDeathTermination : Bool
  valueUnder1014a : Nat
  fraction : Fraction

def ordinaryBasis (b : Basis) :=
  b.beforeGSTafter1015 + min b.gstAttributableToAppreciationBeforeTransfer (b.fmv - b.beforeGSTafter1015)

def basisThousandths (b : Basis) : Int :=
  if b.simultaneousDeathTermination then
    (b.beforeGSTafter1015:Int)*1000 +
      ((b.valueUnder1014a:Int)-b.beforeGSTafter1015)*inclusion b.fraction
  else 1000*ordinaryBasis b

theorem step_limit (b : Basis) :
    b.beforeGSTafter1015 ≤ ordinaryBasis b ∧ ordinaryBasis b ≤ max b.beforeGSTafter1015 b.fmv := by
  unfold ordinaryBasis; omega

theorem death_exempt_unchanged (b : Basis) (death : b.simultaneousDeathTermination)
    (h : inclusion b.fraction = 0) : basisThousandths b = 1000*(b.beforeGSTafter1015:Int) := by
  simp [basisThousandths,death,h,Int.mul_comm]

structure Trustee where
  additionalFromFailed2642cLifetimeNoReturn : Bool
  additionalFromRatioExceedingReturnWithAllocation : Bool
  knowledgeSufficientOfReturnDutyOrRatioError : Bool

def protectedTrustee (x : Trustee) :=
  (x.additionalFromFailed2642cLifetimeNoReturn || x.additionalFromRatioExceedingReturnWithAllocation) &&
   !x.knowledgeSufficientOfReturnDutyOrRatioError

theorem knowledge_defeats (x : Trustee) (k : x.knowledgeSufficientOfReturnDutyOrRatioError) :
    protectedTrustee x = false := by simp [protectedTrustee,k]

inductive Special where
  | transferred (b : Basis)
  | shares (estate645 differentTransferors independentDifferentBeneficiaries : Bool)
  | trustee (t : Trustee)
  | disclaimer

inductive Direction where
  | adjusted (thousandths : Int)
  | partOfEstate | separate | noAuthorityHere
  | protectsAgainstSpecificIncrease (yes : Bool)
  | apply2518

def special : Special → Direction
  | .transferred b => .adjusted (basisThousandths b)
  | .shares e d i => if e then .partOfEstate else if d || i then .separate else .noAuthorityHere
  | .trustee t => .protectsAgainstSpecificIncrease (protectedTrustee t)
  | .disclaimer => .apply2518

def specialRules : Article "US:2654" := ⟨direct (fun _ => true) special⟩

-- §§2661–3 impose regulatory duties. These are the statutory
-- defaults, subject to regulations, holidays and extension rules.
structure Procedure where
  subtitleFProvisionApplicableAndConsistent : Bool
  simultaneousAndCausedByDeath : Bool

def governing (p : Procedure) : Origin := if p.simultaneousAndCausedByDeath then .chapter11 else .chapter12
def administration : Article "US:2661" :=
  ⟨checked (·.subtitleFProvisionApplicableAndConsistent) (·.simultaneousAndCausedByDeath)
    (fun _ => .chapter12) (fun _ => .chapter11) governing (fun _ _ => rfl)⟩

structure Filing where
  event : Event
  practicable : Bool
  estateOrGiftDue : California.Date
  liableTaxYearEnd : California.Date

def nominalDate (x : Filing) :=
  if x.event = .directOther then x.estateOrGiftDue
  else ISO.afterMonths {x.liableTaxYearEnd with day := 15} 4

structure Regulation where
  mustPrescribePersonAndTime : Bool
  mayRequireInformationReturn : Bool
  practicableDefault : Option (Payer × California.Date)

def reporting (x : Filing) : Regulation :=
  ⟨true,true,if x.practicable then some (payer x.event,nominalDate x) else none⟩
def returns : Article "US:2662" := ⟨direct (fun _ => true) reporting⟩

inductive SubjectMatter where
  | recapture2032Ac | noncitizenNonresidentConsistentWithCh11and12
  | trustEquivalent2652bAdjustments | otherNecessaryOrAppropriate

def regulations : Article "US:2663" :=
  ⟨direct (fun _ : SubjectMatter => true) (fun subject => ("Secretary shall prescribe", subject))⟩

theorem filing_default :
    nominalDate ⟨.directOther,true,⟨2026,8,15⟩,⟨2025,12,31⟩⟩ = ⟨2026,8,15⟩ ∧
    nominalDate ⟨.directTrust,true,⟨2026,8,15⟩,⟨2025,12,31⟩⟩ = ⟨2026,4,15⟩ := by decide +kernel

end TaxLaw.GST
