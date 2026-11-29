import TaxLaw.Suspension
namespace TaxLaw.CompanyLife
open California SourceReading Lean

structure Cure where
  writtenByAuthorizedInterestedPerson : Bool
  allReturnsFiled : Bool
  allLiabilitiesPaid : Bool
  securityOrAssumptionAccepted : Bool
  sosNameEndorsed : Bool
  certificate : Option Date
  ftbRestoredAsError : Bool
  deriving ToJson, FromJson, Repr

def secured (c : Cure) := c.securityOrAssumptionAccepted || (c.allReturnsFiled && c.allLiabilitiesPaid)
def ready (c : Cure) := c.writtenByAuthorizedInterestedPerson && secured c && c.sosNameEndorsed
def reinstated (c : Cure) := ready c && c.certificate.isSome

def reinstatement : Article "CA:23305" := ⟨direct (fun _ => true)
  (fun p => (ready p,reinstated p))⟩
def name : Article "CA:23305a" := ⟨direct (fun _ : Cure => true)
  (fun p => (p.sosNameEndorsed,reinstated p,"Foreign assumed name allowed. Preserve accrued rights, actions and defenses subject to §§23304.5–23305.1. Certificate prima facie and recordable."))⟩
def security : Article "CA:23305.2" := ⟨direct (fun _ : Cure => true)
  (fun c => (c.securityOrAssumptionAccepted,"FTB notifies terms. Accepted security satisfies payment prerequisite. Must issue if otherwise sufficient. Returns within reasonable time. No admission or discharge of debt."))⟩
def improveRecovery : Article "CA:23305b" := ⟨direct (fun p : Bool × Bool × Bool => p.1)
  (fun p => ("FTB may revive if collection prospects improve. May limit duration or functions.",
    p.2.1 && p.2.2,"If revived and FTB finds no improvement, may suspend or forfeit again."))⟩

def effectiveRevival (s : Date) (c : Cure) :=
  if !reinstated c then none else if c.ftbRestoredAsError then some s else c.certificate

def restoration : Article "CA:23305c" := ⟨direct (fun _ : Date × Cure × Bool => true)
  (fun p => (effectiveRevival p.1 p.2.1, reinstated p.2.1,p.2.2,
    "Transmit name and number to SOS. Publish revivor, effective date, status and corrected 60-day demand findings."))⟩
def defaultCertificate : Article "CA:23305d" := ⟨direct (fun noticeAndDefaultCertified : Bool => noticeAndDefaultCertified)
  (fun _ => "Prima facie evidence of notice and nonpayment or nonfiling.")⟩
def goodStanding : Article "CA:23305e" := ⟨direct (fun _ : Nat => true)
  (fun cost => ("FTB may provide status verification at reasonable cost, proceeds per §19604.",cost))⟩

-- §23305.1. Compute the penalty only for the proper period.
-- Charge inputs cover that whole period. Prior revivor selects
-- the suspension start and its own tax ceiling and floor.
structure Relief where
  correctApplicationAndPeriod : Bool
  ordinaryTaxYearStart : Date
  priorRevivorForPeriod : Bool
  suspensionStart : Date
  periodTax : Nat
  hypothetical17941And42or23151 : Nat
  minimum17941or23153 : Nat
  exemptUBIT : Option Nat
  metReturnsPaymentsAndPenalty : Bool
  approvedDisclosurePerformedAndNotVoid : Bool
  secured23305_2 : Bool
  grantedOn : Date
  deriving ToJson, FromJson, Repr

def begin (r : Relief) := if r.priorRevivorForPeriod then r.suspensionStart else r.ordinaryTaxYearStart
def chargeDays (r : Relief) := Home.ordinal r.grantedOn + 1 - Home.ordinal (begin r)
def price (r : Relief) :=
  let basis := chargeDays r*100
  if r.priorRevivorForPeriod then
    match r.exemptUBIT with
    | some tax => min tax basis
    | none => max r.minimum17941or23153 (min r.hypothetical17941And42or23151 basis)
  else min r.periodTax basis

def reliefOK (r : Relief) :=
  r.correctApplicationAndPeriod && (begin r).stamp ≤ r.grantedOn.stamp &&
    (r.metReturnsPaymentsAndPenalty || r.approvedDisclosurePerformedAndNotVoid || r.secured23305_2)

def cures (r : Relief) (d : Date) (finalRescission : Bool) :=
  !finalRescission && reliefOK r && (begin r).stamp ≤ d.stamp && d.stamp ≤ r.grantedOn.stamp

def eliminate : Article "CA:23305.1" := ⟨direct (fun t : Relief × Date × Bool => reliefOK t.1)
  (fun t => (price t.1,cures t.1 t.2.1 t.2.2,
   "On demand subject to §23305.2. Cure contracts and §23302(d) realty transfers within period against parties and third parties. Public, recordable prima facie certificate specifying period. For 1990 revivors check Stats. 1990 Ch. 926 §17."))⟩

theorem final_order_survives (r : Relief) (d : Date) : cures r d true = false := by simp [cures]

theorem revivor_band (r : Relief) (revived : r.priorRevivorForPeriod = true)
    (biz : r.exemptUBIT = none) (compatible : r.minimum17941or23153 ≤ r.hypothetical17941And42or23151) :
    r.minimum17941or23153 ≤ price r ∧ price r ≤ r.hypothetical17941And42or23151 := by
  simp only [price, revived, biz, ↓reduceIte]; omega

structure Dormant where
  statutoryDomesticCorporationOrLLC : Bool
  neverActiveOrPriorReturnsComplete : Bool
  writtenSwornIdleStoppedNoAssets : Bool
  dissolvedOrCanceledBeforeGrant : Bool
  qualifiedTax : Nat
  minimumOrAnnualTax : Nat
  eligibleInterestAndPenaltiesIncluding19141 : Nat
  excludedIncomeLLCFeeOrAuditAmounts : Nat
  approved : Bool
  discoveredUndisclosedAssetsOrContinuedTrade : Bool
  accrued19101OnPenalty : Nat

def mayAbate (x : Dormant) :=
  x.statutoryDomesticCorporationOrLLC && x.neverActiveOrPriorReturnsComplete &&
    x.writtenSwornIdleStoppedNoAssets && x.dissolvedOrCanceledBeforeGrant

def abatedTax (x : Dormant) := if mayAbate x && x.approved then min x.qualifiedTax x.minimumOrAnnualTax else 0
def abatedAll (x : Dormant) := abatedTax x +
  if mayAbate x && x.approved then x.eligibleInterestAndPenaltiesIncluding19141 else 0

def recaptureDoubled (x : Dormant) :=
  if mayAbate x && x.approved && x.discoveredUndisclosedAssetsOrContinuedTrade then
    2*(abatedAll x+x.accrued19101OnPenalty)+abatedTax x else 0

def inactive : Article "CA:23310" := ⟨direct mayAbate
  (fun x => (abatedTax x,abatedAll x,x.excludedIncomeLLCFeeOrAuditAmounts,
             "FTB may issue rules without Gov. Code Ch. 3.5."))⟩
def takeBack : Article "CA:23311" := ⟨direct (fun x => 0 < recaptureDoubled x)
  (fun x => (recaptureDoubled x,"Half-dollar units. Immediately due. Interest from unextended due date to abatement. Additional penalties may apply. No §19031 ff. deficiency procedures."))⟩

theorem dormant_cap (x : Dormant) : abatedTax x ≤ x.minimumOrAnnualTax := by
  unfold abatedTax; split <;> omega

end TaxLaw.CompanyLife
