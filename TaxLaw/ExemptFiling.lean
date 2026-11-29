import TaxLaw.ExemptRecognition

namespace TaxLaw.TaxExempt
open SourceReading Lean

inductive Receipts where
  | first (grossPlusPledges : Nat)
  | second (current previous : Nat)
  | ongoing (current previous before : Nat)
  deriving Repr, ToJson, FromJson
def small : Receipts → Bool
  | .first v => v ≤ 75000
  | .second a b => a+b ≤ 120000
  | .ongoing a b c => a+b+c ≤ 150000

inductive AnnualKind where
  | none | full199 | canUse199N
  deriving Repr, ToJson, DecidableEq

def informationReturn (excluded foundationOr4947 : Bool) (amounts : Receipts) : AnnualKind :=
  if excluded then .none
  else if foundationOr4947 || !small amounts then .full199
  else .canUse199N

structure Enforcement where
  charitableCorpFilingDuty : Bool
  agReportedInWriting : Bool
  ftbIntentMailedDay : Option Nat
  preActReportEffectiveDay : Option Nat
  agClearanceReceivedDay : Option Nat
  asOfDay : Nat
  deriving Repr, ToJson, FromJson

def revocationDay (r : Enforcement) : Option Nat := do
  let mail ← r.ftbIntentMailedDay
  let stop := (r.preActReportEffectiveDay.getD mail)+120
  if r.charitableCorpFilingDuty && r.agReportedInWriting && mail ≤ r.asOfDay &&
     stop < r.asOfDay && !r.agClearanceReceivedDay.any (· ≤ stop)
  then some (stop+1) else none

def mustRevoke : Article "CA:23703" :=
  ⟨direct Enforcement.charitableCorpFilingDuty revocationDay⟩

structure Annual where
  excludedClass : Bool
  privateFoundation : Bool
  charitableTrust4947 : Bool
  receipts : Receipts
  precedingConsecutiveRequiredReturnsOrNoticesUnfiled : Nat
  failureForCurrentAfterDueDate : Bool
  monthsOrPartsAfterExtension : Nat
  reasonableCause : Bool
  demandMonthsPrivateFoundation : Nat
  personalReasonableCause : Bool
  agEnforcement : Enforcement
  deriving Repr, ToJson, FromJson
structure AnnualFinding where
  information : AnnualKind
  organizationPenaltyOnDemand : Nat
  aggregatePersonalPenaltyOnDemand : Nat
  revocationByThirdDueDate : Bool
  canSeekRetroactiveReasonableCauseReinstatement : Bool
  agRevocationDay : Option Nat
  deriving Repr, ToJson, DecidableEq

def reporting (s : Annual) : AnnualFinding :=
  let i := informationReturn s.excludedClass (s.privateFoundation || s.charitableTrust4947) s.receipts
  let delay := i == .full199 && !s.reasonableCause
  let removed := s.precedingConsecutiveRequiredReturnsOrNoticesUnfiled ≥ 2 &&
    s.failureForCurrentAfterDueDate && i != .none
  ⟨i,if delay then min 40 (5*s.monthsOrPartsAfterExtension) else 0,
    if i == .full199 && s.privateFoundation && !s.personalReasonableCause then min 25 (5*s.demandMonthsPrivateFoundation) else 0,
    removed,removed && s.reasonableCause,revocationDay s.agEnforcement⟩

def returnObligation : Article "CA:23772" := ⟨direct (fun _ => true) reporting⟩

theorem demand_caps (s : Annual) :
    (reporting s).organizationPenaltyOnDemand ≤ 40 ∧
    (reporting s).aggregatePersonalPenaltyOnDemand ≤ 25 := by
  simp only [reporting]; split <;> split <;> omega

theorem small_by_average (a b c : Nat) (s : a+b+c ≤ 150000) :
    informationReturn false false (.ongoing a b c) = .canUse199N ∧
    informationReturn false true (.ongoing a b c) = .full199 := by
  simp [informationReturn,small,s]

structure UnrelatedReturn where
  exemptWithArticle2Income : Bool
  isCoverdell : Bool
  grossUnrelated : Nat
def needs109 (unrelatedGross : Nat) : Option Bool :=
  if unrelatedGross = 1000 then none else some (decide (1000 < unrelatedGross))
def file109 : Article "CA:23771" :=
  ⟨direct UnrelatedReturn.exemptWithArticle2Income
    (fun x => (if x.isCoverdell then 4 else 5,15,"verified return, report activities and pay 23731",
      needs109 x.grossUnrelated))⟩

theorem instructions_disagree_only_at_equality (gross : Nat) :
    (needs109 gross = none ↔ gross = 1000) ∧
    (needs109 gross = some true ↔ 1000 < gross) := by
  unfold needs109; split <;> simp_all

structure Statement where
  exemptAnnualInformation : Bool
  sincerelyRefusingReligious : Bool
  churchOrPurelyReligiousOrder : Bool
def extraStatement : Article "CA:23774" :=
  ⟨direct Statement.exemptAnnualInformation (fun z =>
    ("if required, due month 5 day 15 with identity, major activities, sources, exemption section",
      z.sincerelyRefusingReligious,!z.churchOrPurelyReligiousOrder))⟩
structure Compliance where
  domestic : Bool
  failedByLastDayMonth12 : Bool
  renamingOnly : Bool
  anyRequiredReturnOrPaymentMissed : Bool
  examinationNoncompliance : Bool
  activitiesExceeded : Bool
  submittedRevivor : Bool
  requiredNewApplication : Bool
  submittedNewApplication : Bool
  filedAndPaidPriorPeriods : Bool
  suspensionPeriodsReportedAndPaid : Bool
  correctedFutureExemptAndPaidGapTax : Bool
def powers : Article "CA:23775" :=
  ⟨direct (fun z : Compliance => z.failedByLastDayMonth12 && !z.renamingOnly)
    (fun z => if z.domestic then "may suspend" else "may forfeit within California")⟩
def revival : Article "CA:23776" :=
  ⟨direct (fun q : Compliance => q.submittedRevivor)
    (fun q => (!q.requiredNewApplication || q.submittedNewApplication) &&
      q.filedAndPaidPriorPeriods && q.suspensionPeriodsReportedAndPaid)⟩
def revokeOption : Article "CA:23777" :=
  ⟨direct (fun z : Compliance => z.anyRequiredReturnOrPaymentMissed ||
      z.examinationNoncompliance || z.activitiesExceeded) (fun _ => "may revoke")⟩
def canSeekRestoration (z : Compliance) :=
  z.submittedNewApplication && z.filedAndPaidPriorPeriods &&
    (!z.activitiesExceeded || z.correctedFutureExemptAndPaidGapTax)
def restoration : Article "CA:23778" := ⟨direct (fun _ => true) canSeekRestoration⟩

def missing (timely := true) (foundation := false) (months := 0) : Annual :=
  let state : Enforcement := ⟨true,true,some 10,none,some (if timely then 130 else 131),140⟩
  ⟨false,foundation,false,.ongoing 73000 31000 46000,2,months > 0,months,false,months-2,false,state⟩

theorem independent_deadlines :
    (reporting (missing true)).agRevocationDay = none ∧
    (reporting (missing false)).agRevocationDay = some 131 ∧
    (reporting (missing true false 1)).revocationByThirdDueDate ∧
    (reporting (missing true false 1)).organizationPenaltyOnDemand = 0 ∧
    (reporting (missing true true 8)).aggregatePersonalPenaltyOnDemand = 25 :=
    by decide +kernel
end TaxLaw.TaxExempt
