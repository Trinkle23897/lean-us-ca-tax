import TaxLaw.CheckCorporateStatePresence

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck
open California (Date)

/-- A dated California incorporation or a qualification to transact
    intrastate business. Release is the effective date under §23331.
    For a corporate LLC use the legally effective cancellation date. -/
structure Enrollment where
  domestic : Bool
  entered : Date
  released : Option Date
  firstBusiness : Option Date
  ceasedBusiness : Option Date
  deriving Repr, ToJson, FromJson

def Enrollment.ready (r : Enrollment) :=
  r.entered.valid && r.firstBusiness.all Date.valid &&
    r.ceasedBusiness.all (fun d => d.valid && r.firstBusiness.any (fun f => f.stamp ≤ d.stamp)) &&
    r.released.all (fun d => d.valid && r.entered.stamp ≤ d.stamp)

def Enrollment.begins (r : Enrollment) :=
  min r.entered.stamp ((r.firstBusiness.getD r.entered).stamp)

def Enrollment.ends (r : Enrollment) : Option Nat :=
  r.released.bind fun filed =>
    if r.firstBusiness.isNone then some filed.stamp
    else r.ceasedBusiness.map (fun stop => max filed.stamp stop.stamp)

def windowApplies (r : Enrollment) (t : Dates) :=
  r.begins ≤ t.last.stamp && (r.ends.all fun endAt => t.first.stamp ≤ endAt)

def WindowApplies (r : Enrollment) (t : Dates) :=
  (r.entered.stamp ≤ t.last.stamp ∨ ∃ d, r.firstBusiness = some d ∧ d.stamp ≤ t.last.stamp) ∧
  (∀ d, r.released = some d → t.first.stamp ≤ d.stamp ∨
    (r.firstBusiness ≠ none ∧ ∀ e, r.ceasedBusiness = some e → t.first.stamp ≤ e.stamp))

theorem earlier_start_later_stop (r : Enrollment) (t : Dates) :
    windowApplies r t ↔ WindowApplies r t := by
  simp only [windowApplies, WindowApplies, Enrollment.begins, Enrollment.ends]
  rcases r with ⟨d,en,rel,first,stop⟩
  cases first <;> cases rel <;> cases stop <;> simp <;> grind

/-- Chapter reach follows classification under §§23038–23039. The
    authorities in the last alternative are *other* express exemptions. -/
inductive Classification where
  | corporation | chapter3AssociationOnly | noncorporate
  | exempt (constitutionalProvisionOrPart11Section : String)
  deriving Repr, ToJson, FromJson, DecidableEq

inductive FirstYearException where
  | lp17935 | llc17941 | llp17948 | charity23703
  | ric851 | reit856 | remic860D | qsub1361b3
  deriving Repr, ToJson, FromJson, DecidableEq

inductive Mining where
  | ordinary
  | gold (inactive : Bool) (minedInStateSince1950 : Bool)
  | quicksilver (inactive : Bool) (minedInStateSince1971 : Bool) (consecutiveMonthsInactive : Nat)
  deriving Repr, ToJson, FromJson

def miner : Mining → Bool
  | .ordinary => false
  | .gold idle since => idle && !since
  | .quicksilver idle since months => (idle && !since) || months ≥ 24

def InactiveMiner : Mining → Prop
  | .ordinary => False
  | .gold idle since => idle ∧ ¬since
  | .quicksilver idle since months => 24 ≤ months ∨ (idle ∧ ¬since)

theorem mining_status (m : Mining) : miner m ↔ InactiveMiner m := by
  cases m <;> simp [miner,InactiveMiner,or_comm]

/-- Months of inactivity and the since-year tests concern mining only. -/
structure Service where
  owners : Nat
  ownerInUSArmedForces : Bool
  calledToActiveDutyOrServiceThisYear : Bool
  executiveOrderCombatOrHomelandDefense : Bool
  temporaryTrainingOrProcessingOnly : Bool
  permanentStationChange : Bool
  allCaliforniaSourceIncomeCents : Int
  net24341Cents : Int
  ceasedOperation : Bool
  deriving Repr, ToJson, FromJson

def smallDeployed (m : Service) :=
  m.owners == 1 && m.ownerInUSArmedForces && m.calledToActiveDutyOrServiceThisYear &&
    m.executiveOrderCombatOrHomelandDefense && !m.temporaryTrainingOrProcessingOnly &&
    !m.permanentStationChange && m.allCaliforniaSourceIncomeCents ≤ 25000000 &&
    (m.net24341Cents < 0 || m.ceasedOperation)

def DeployedRelief (m : Service) :=
  (m.ceasedOperation ∨ m.net24341Cents < 0) ∧ m.allCaliforniaSourceIncomeCents ≤ 25000000 ∧
   m.owners = 1 ∧ m.ownerInUSArmedForces ∧ m.executiveOrderCombatOrHomelandDefense ∧
   m.calledToActiveDutyOrServiceThisYear ∧ ¬m.permanentStationChange ∧
   ¬m.temporaryTrainingOrProcessingOnly

theorem deployed_owner (m : Service) : smallDeployed m ↔ DeployedRelief m := by
  simp [smallDeployed, DeployedRelief]
  grind

/-- Ordinals are consecutive *taxable* years, including short taxable
    years. A calendar-year difference can give the wrong exemption. -/
structure Cooperative where
  organizedAsNonprofitUnder54001 : Bool
  organizedYear : Nat
  firstTaxYearCertified54042b : Option Nat
  currentTaxYearOrdinal : Nat
  deriving Repr, ToJson, FromJson

def cooperativeTerm (p : Cooperative) :=
  p.organizedAsNonprofitUnder54001 && p.organizedYear ≥ 1994 &&
    p.firstTaxYearCertified54042b.any fun y =>
      y ≤ p.currentTaxYearOrdinal && p.currentTaxYearOrdinal - y < 5

def FiveYears (p : Cooperative) :=
  p.organizedAsNonprofitUnder54001 ∧ 1994 ≤ p.organizedYear ∧
    ∃ y, p.firstTaxYearCertified54042b = some y ∧
      y ≤ p.currentTaxYearOrdinal ∧ p.currentTaxYearOrdinal ≤ y+4

theorem five_certified_years (p : Cooperative) : cooperativeTerm p ↔ FiveYears p := by
  unfold cooperativeTerm FiveYears
  cases p.firstTaxYearCertified54042b <;> simp
  grind

/-- Only prior taxable years of the California taxpayer enter this list.
    The activity record supplies the realized transactions in each period. -/
structure EarlierPeriod where
  period : Dates
  operatedOtherThanRegistration : Bool
  deriving Repr, ToJson, FromJson

def unused (p : EarlierPeriod) := !p.operatedOtherThanRegistration && p.period.dayCount ≤ 15

def EarlierDormant (p : EarlierPeriod) :=
  ¬p.operatedOtherThanRegistration ∧ civilDay p.period.last < civilDay p.period.first+15

theorem unused_first (p : EarlierPeriod) : unused p ↔ EarlierDormant p := by
  simp [unused, EarlierDormant, Dates.dayCount]
  omega

end TaxLaw.CheckCorporate
