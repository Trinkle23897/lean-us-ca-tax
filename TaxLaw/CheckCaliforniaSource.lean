import TaxLaw.StatutoryCheck
import TaxLaw.ResidentDates
import TaxLaw.Standard

/-! TY 2025. Determine residence for an interval before sourcing an item.
    Use the calendar and investment rules of the joint return. -/
namespace TaxLaw.CheckCaliforniaSource
open Lean StatutoryCheck Assess Residency

structure Stay where
  annual : Presumption
  leg : Leg
  deriving Repr, FromJson, ToJson

def Admits (q : Stay) (r : Finding) : Prop :=
  legDates q.leg ∧ ResidentResult q.leg r ∧
    (r.resident = some false → ¬q.annual.moreThanNineMonths ∨ q.annual.satisfactoryTemporaryEvidence)

def established (q : Stay) :=
  (localStatus q.leg).filter (fun r =>
    r.resident != some false || !(presumed q.annual).isSome)

theorem supported (q : Stay) (r : Finding) :
    established q = some r ↔ Admits q r := by
  have eq := branches_of_residence q.leg r
  unfold established Admits
  cases h : localStatus q.leg <;>
    simp [Option.filter,presumed,California.Sourcing.presumedResident,h] at * <;> grind

/-- The withholding, income allocation and tax-return paths must agree on
    residence even if an interval is incomplete or the presumption conflicts. -/
theorem same_residence (q : Stay) :
    (established q).bind Finding.resident = during q.annual q.leg := by
  unfold established during localStatus finalStatus
  cases legDates q.leg <;> cases determine 2025 (factsFor q.leg) <;>
    cases presumed q.annual <;> simp [Finding.resident, Option.filter]

def unresolved (q : Stay) :=
  if !legDates q.leg then "Check the dates, contract, visits and annual income records."
  else if office (factsFor q.leg) && harbor 2025 (factsFor q.leg) then
    "Both §17014(b) and (d) apply on the supplied facts. Determine priority."
  else "Resolve temporary purpose and any unrebutted §17016 presumption."

structure Status where
  resident : Bool
  reason : Finding
  deriving Repr, DecidableEq, ToJson

def result (r : Finding) : Outcome Status :=
  let a := Status.mk (r.resident == some true) r
  if r == .office || r == .safeHarbor then .special a else .ordinary a

def Residence (q : Stay) (y : Outcome Status) :=
  (∃ r, Admits q r ∧ y = result r) ∨
    ((∀ r, ¬ Admits q r) ∧ y = .needs (unresolved q))

def reside (q : Stay) : Outcome Status :=
  match established q with
  | none => .needs (unresolved q)
  | some r => result r

theorem residence_exact (q : Stay) (y : Outcome Status) : reside q = y ↔ Residence q y := by
  simp only [reside,Residence,← supported]
  cases established q <;> simp [eq_comm]

def offshore : Stay := ⟨⟨false,false⟩,temporary firstBlock false (.employed awayExample)⟩
def residence := rule Residence reside residence_exact offshore

theorem two_deeming_rules :
    let post := {offshore with leg := {offshore.leg with applicableUSPostOfSelfOrSpouse := .electedUS}}
    reside offshore = .special ⟨false,.safeHarbor⟩ ∧
    reside post = .needs (unresolved post) ∧
    reside {post with leg := {post.leg with departure := .other}} = .special ⟨true,.office⟩ :=
  by decide +kernel

/-- These sections determine income for the nonresident portion. Income
    during the resident portion is handled separately under §17041. -/
def nonresident {E : Type} (q : Stay) (answer : Outcome E) : Outcome E :=
  match during q.annual q.leg with
  | none => .needs (unresolved q)
  | some true => .outside
  | some false => answer

def Applicable {E : Type} (q : Stay) (item : Outcome E → Prop) (y : Outcome E) :=
  ((∀ r, ¬Admits q r) ∧ y = .needs (unresolved q)) ∨
  (∃ r, Admits q r ∧ r.resident = some true ∧ y = .outside) ∨
  (∃ r, Admits q r ∧ r.resident = some false ∧ item y)

theorem nonresident_exact {E : Type} (q : Stay) (z y : Outcome E) :
    nonresident q z = y ↔ Applicable q (fun a => z = a) y := by
  have supportedFinding (r : Finding) (h : established q = some r) : r ≠ .review := by
    have := ((supported q r).mp h).2.1
    intro e; subst r; exact this
  simp only [Applicable,nonresident,← same_residence,← supported]
  cases h : established q with
  | none => simp [eq_comm]
  | some r =>
    have := supportedFinding r h
    cases r <;> simp_all [Finding.resident] <;> exact eq_comm

/-- RTC §17955 can override ordinary situs and the active trading rule.
    Use a signed amount so the same decision reaches gains and losses. -/
def Ninety (r : Situs.Ratios) :=
  100 * Situs.eligibleCost r ≥ 90 * r.allAssetCost ∧
  100 * r.interestDividendsAndQualifyingGains ≥ 90 * r.grossIncome

def Security : Situs.Asset → Prop
  | .other x => x
  | .partnershipInterest r => Ninety r
  | _ => True

def OwnerQualifies (income : Situs.Receipt) : Situs.Owner → Prop
  | .direct onlyLocalBroker => onlyLocalBroker
  | .partner r => Ninety r
  | .beneficiary r onlyInvestmentAccount => Ninety r ∧ onlyInvestmentAccount
  | .unitHolder851 => income = .ordinaryDividend ∨ income = .qualifiedDividend

def Protected (i : Situs.Investment) :=
  Security i.asset ∧ i.receipt ≠ .other ∧ OwnerQualifies i.receipt i.owner ∧
  ¬i.linksToDistinctLocalBusinessWithInterest ∧ ¬i.acquiredWithLocalBusinessWorkingCapital

theorem protected_investment (i : Situs.Investment) : Situs.excluded i ↔ Protected i := by
  have a : Situs.qualifying i.asset ↔ Security i.asset := by
    cases i.asset <;> simp [Situs.qualifying,Security,Situs.two_tests,Ninety]
  have b : Situs.passes i.receipt i.owner ↔ OwnerQualifies i.receipt i.owner := by
    cases i.owner <;> simp [Situs.passes,OwnerQualifies,Situs.two_tests,Ninety]
  simp [Situs.excluded,Situs.eligible,Situs.business,Protected,a,b,and_assoc]

structure Holding where
  amountCents : Int
  situs : Situs.Intangible
  investment : Situs.Investment
  deriving Repr, FromJson, ToJson

def Trade (s : Situs.Intangible) :=
  s.localTradesOrBrokerOrders ∧ s.regularSystematicContinuousBusiness ∧ s.profitOrGainFromThatActivity

def ratiosMissing : Outcome Int := .needs "Check the investment ratios and their denominators."
def securityAmount (x : Holding) : Outcome Int :=
  if !Situs.valid x.investment then ratiosMissing
  else if Situs.excluded x.investment then .special 0
  else if Situs.trading x.situs then .special x.amountCents
  else .ordinary (if x.situs.businessSitus then x.amountCents else 0)

def SecurityAmount (x : Holding) (y : Outcome Int) :=
  (¬Situs.valid x.investment ∧ y = ratiosMissing) ∨
  (Situs.valid x.investment ∧
    ((Protected x.investment ∧ y = .special 0) ∨
     (¬Protected x.investment ∧
      ((Trade x.situs ∧ y = .special x.amountCents) ∨
       (¬Trade x.situs ∧ y = .ordinary (if x.situs.businessSitus then x.amountCents else 0))))))

theorem sourced_exact (x : Holding) (y : Outcome Int) : securityAmount x = y ↔ SecurityAmount x y := by
  have t : Situs.trading x.situs ↔ Trade x.situs := by simp [Situs.trading,Trade,and_assoc]
  simp only [securityAmount,SecurityAmount,← protected_investment,← t]
  grind

theorem same_source (x : Holding) (h : Situs.valid x.investment) :
    let amount := Situs.share x.amountCents false x.situs x.investment
    securityAmount x = .ordinary amount ∨ securityAmount x = .special amount := by
  simp only [securityAmount,h,Situs.investor_priority,Situs.inState]
  grind

/-- Single income item identified by its period of receipt. -/
structure Item (X : Type) where
  stay : Stay
  income : X
  deriving Repr, FromJson, ToJson

def sourceRule {X E : Type} [Repr X] [ToJson X] [FromJson X]
    [Repr E] [ToJson E] [DecidableEq E]
    (relation : X → Outcome E → Prop) (amount : X → Outcome E)
    (check : ∀ x y, amount x = y ↔ relation x y) (sample : X) : Rule :=
  rule (fun (p : Item X) => Applicable p.stay (relation p.income))
    (fun p => nonresident p.stay (amount p.income))
    (fun p y => by rw [nonresident_exact]; simp only [Applicable,check]) ⟨offshore,sample⟩

def stock : Holding :=
  ⟨1500000,⟨false,true,false,true⟩,⟨.listed .stockOrConvertible,.direct true,.long,false,false⟩⟩

def securities := sourceRule SecurityAmount securityAmount sourced_exact stock

inductive Distribution where
  | neitherDistributedNorDistributable
  | otherIncome (californiaSourceCents : Int)
  | intangible (beneficiaryHolding : Holding)
  deriving Repr, FromJson, ToJson

def beneficiary : Situs.Owner → Bool
  | .beneficiary .. => true
  | _ => false

def wrongOwner : Outcome Int := .needs "Identify the beneficiary, trust ratios and fiduciary contact."

def distribution : Distribution → Outcome Int
  | .neitherDistributedNorDistributable => .outside
  | .otherIncome amount => .ordinary amount
  | .intangible h => if beneficiary h.investment.owner then securityAmount h else wrongOwner

def Distributed (x : Distribution) (y : Outcome Int) : Prop :=
  match x with
  | .neitherDistributedNorDistributable => y = .outside
  | .otherIncome amount => y = .ordinary amount
  | .intangible h => (beneficiary h.investment.owner ∧ SecurityAmount h y) ∨
      (¬beneficiary h.investment.owner ∧ y = wrongOwner)

theorem beneficiary_situs (x : Distribution) (y : Outcome Int) :
    distribution x = y ↔ Distributed x y := by
  cases x <;> simp only [distribution,Distributed,← sourced_exact] <;> grind

def trustStock : Holding :=
  {stock with
    situs := {stock.situs with businessSitus := true}
    investment := {stock.investment with owner := .beneficiary ⟨90,0,0,100,90,100⟩ true}}
def trust := sourceRule Distributed distribution beneficiary_situs (.intangible trustStock)

theorem trust_at_ninety :
    let under := {trustStock with investment :=
      {trustStock.investment with owner := .beneficiary ⟨89,0,0,100,90,100⟩ true}}
    distribution (.intangible trustStock) = .special 0 ∧
    distribution (.intangible under) = .ordinary 1500000 :=
  by decide +kernel

def RetirementPayments (b : Situs.Benefits) :=
  (b.equalIgnoringPermittedAdjustments ∧ b.atLeastAnnual ∧
    (b.lifeOrJointLifeOrExpectancies ∨ b.periodYears ≥ 10)) ∨
  (b.afterRelevantEmploymentEnds ∧ b.solelyExcessOverListedPlanLimits)

def RetirementPlan : Situs.Plan → Prop
  | .other => False
  | .nonqualified3121v2c b => RetirementPayments b
  | .partner7701a2 retired written service previous b =>
      retired ∧ written ∧ service ∧ previous ∧ RetirementPayments b
  | _ => True

theorem pension_covered (p : Situs.Plan) : Situs.qualified p ↔ RetirementPlan p := by
  cases p <;> simp [Situs.qualified,Situs.pattern,RetirementPlan,RetirementPayments,and_assoc]

def Retirement (p : Situs.Plan) (y : Outcome Bool) :=
  (RetirementPlan p ∧ y = .ordinary true) ∨ (¬RetirementPlan p ∧ y = .ordinary false)

theorem retirement_exact (p : Situs.Plan) (y : Outcome Bool) :
    Outcome.ordinary (Situs.qualified p) = y ↔ Retirement p y := by
  simp only [Retirement,← pension_covered]
  cases Situs.qualified p <;> simp [eq_comm]

def retirement := sourceRule Retirement (fun p => .ordinary (Situs.qualified p)) retirement_exact
  (.partner7701a2 true true true true ⟨true,true,false,10,false,false⟩)

/-- Compensation assessed one payer and one protected capacity at a time.
    Duties and state of residence are determined under the named federal
    statute. Mere exemption from withholding does not exclude income. -/
inductive Work where
  | pilot (licensedOrAuthorizedAssignedPilot : Bool) (states : Nat)
  | crew (regularMasterOfficerOrCrewOnNavigableWaters : Bool) (states : Nat)
  | rail (boardJurisdiction regularRailroadDuties : Bool) (states : Nat)
  | motor (regulatedOrPrivateCarrier employee31132 regularVehicleDuties : Bool) (states : Nat)
  | military (militaryPayUnderOrders domiciledElsewhere : Bool)
  | spouse (servicesWhileHereSolelyToAccompanyMemberUnderOrders domiciledElsewhere : Bool)
  deriving Repr, ToJson, FromJson

def protectiveLaw : Work → Situs.Protection
  | .pilot b n | .crew b n => if b && n > 1 then .seaman11108 else .notProtected
  | .rail j r n => if j && r && n > 1 then .rail11502 else .notProtected
  | .motor j e r n => if j && e && r && n > 1 then .motor14503 else .notProtected
  | .military b d | .spouse b d => if b && d then .military571 else .notProtected

def LocatedElsewhere : Work → Prop
  | .pilot b n | .crew b n => b ∧ n ≥ 2
  | .rail j r n => j ∧ r ∧ n ≥ 2
  | .motor j e r n => j ∧ e ∧ r ∧ n ≥ 2
  | .military b d | .spouse b d => b ∧ d

theorem pay_protection (w : Work) :
    protectiveLaw w ≠ .notProtected ↔ LocatedElsewhere w := by
  cases w <;> simp [protectiveLaw,LocatedElsewhere,and_assoc] <;> omega

/-- Aircraft duty must be regularly assigned in at least two states.
    All time inputs use the same units and are for the calendar year.
    Ordinary flight duty is a full-year nonresident pay allocation.
    It assumes no separate pay allocation exceeding 50% if the time test fails.
    Compare the FTB manual's scheduled-time numerator with time spent
    in California (Pub. 1031) and the literal 50%-of-pay reading.
    Union leave is carrier pay during an authorized absence for union service.
    Compare time as if serving full time. -/
inductive GrossItem where
  | other (stateSourceCents : Int)
  | compensation (beforeProtectionCents : Nat) (work : Work)
  | interstateFlight (payCents scheduledHere scheduledAll actualHere : Nat)
  | airlineUnionLeave (otherwiseSourcedCents ifFullTimeHere ifFullTimeAll : Nat)
  deriving Repr, ToJson, FromJson

inductive Sourced where
  | amount (stateSourceCents : Int)
  | protectedPay (byLaw : Situs.Protection) (omitMilitaryPayWhenSettingRate : Bool)
  | compareFlight (scheduledNumeratorCents spentNumeratorCents denominator sourcedAtExactlyHalfCents : Nat)
  deriving Repr, DecidableEq, ToJson

def memberPay : Work → Bool
  | .military .. => true
  | _ => false

def flightRecords : Outcome Sourced := .needs "Check the annual flight schedule and the two-state assignment."
def flight (a ca total actual : Nat) (unionLeave : Bool) : Outcome Sourced :=
  if total = 0 ∨ ca > total ∨ actual > total then flightRecords
  else if 2 * ca ≤ total then .special (.protectedPay .air40116 false)
  else if unionLeave then .ordinary (.amount a)
  else .special (.compareFlight (a * ca) (a * actual) total 0)

def Flight (a ca total actual : Nat) (unionLeave : Bool) (y : Outcome Sourced) :=
  ((total = 0 ∨ total < ca ∨ total < actual) ∧ y = flightRecords) ∨
  (0 < total ∧ ca ≤ total ∧ actual ≤ total ∧
    ((ca ≤ total - ca ∧ y = .special (.protectedPay .air40116 false)) ∨
    (total - ca < ca ∧
      ((unionLeave ∧ y = .ordinary (.amount a)) ∨
       (¬unionLeave ∧ y = .special (.compareFlight (a * ca) (a * actual) total 0))))))

theorem flight_majority (a ca total actual : Nat) (leave : Bool) (y : Outcome Sourced) :
    flight a ca total actual leave = y ↔ Flight a ca total actual leave y := by
  unfold flight Flight
  grind

def gross : GrossItem → Outcome Sourced
  | .other a => .ordinary (.amount a)
  | .compensation a w =>
    if protectiveLaw w == .notProtected then .ordinary (.amount a)
    else .special (.protectedPay (protectiveLaw w) (memberPay w))
  | .interstateFlight a ca total actual => flight a ca total actual false
  | .airlineUnionLeave a ca total => flight a ca total ca true

def Gross (item : GrossItem) (y : Outcome Sourced) : Prop :=
  match item with
  | .other a => y = .ordinary (.amount a)
  | .compensation a w =>
    (LocatedElsewhere w ∧ y = .special (.protectedPay (protectiveLaw w) (memberPay w))) ∨
    (¬LocatedElsewhere w ∧ y = .ordinary (.amount a))
  | .interstateFlight a ca total actual => Flight a ca total actual false y
  | .airlineUnionLeave a ca total => Flight a ca total ca true y

theorem pay_exact (item : GrossItem) (y : Outcome Sourced) : gross item = y ↔ Gross item y := by
  cases item <;> simp only [gross,Gross,← pay_protection,← flight_majority] <;> grind

theorem same_protected_pay (a : Nat) (w : Work) :
    (gross (.compensation a w) = .ordinary (.amount a) ∧
       Situs.gross ⟨true,a,protectiveLaw w⟩ = a) ∨
    (gross (.compensation a w) = .special (.protectedPay (protectiveLaw w) (memberPay w)) ∧
       Situs.gross ⟨true,a,protectiveLaw w⟩ = 0) := by
  unfold gross Situs.gross
  grind

theorem scheduled_half :
    gross (.interstateFlight 10000000 500 1000 500) = .special (.protectedPay .air40116 false) ∧
    gross (.interstateFlight 10000000 501 1000 501) = .special (.compareFlight 5010000000 5010000000 1000 0) ∧
    gross (.interstateFlight 10000000 501 1000 495) = .special (.compareFlight 5010000000 4950000000 1000 0) ∧
    gross (.airlineUnionLeave 6000000 501 1000) = .ordinary (.amount 6000000) ∧
    gross (.compensation 3000000 (.military true true)) = .special (.protectedPay .military571 true) ∧
    gross (.compensation 3000000 (.spouse true true)) = .special (.protectedPay .military571 false) :=
  by decide +kernel

def wages := sourceRule Gross gross pay_exact (.interstateFlight 10000000 501 1000 501)


/-- §17073.5(d). Apply the CCPI factor to the previous single amount.
    Use twice its rounded value for the other bracket. -/
def lower2025 : Int := (5540 * 103 + 50) / 100
def upper2025 := 2 * lower2025

theorem cpi_2025 : lower2025 = 5706 ∧ upper2025 = 11412 := by decide +kernel

structure Deduction where
  filing : TaxCode.Individual.Filing
  electStandard : Bool
  spouseOrRdpItemizes : Bool
  ineligibleAlien : Bool
  shortPeriodAfterAccountingChange : Bool
  estateTrustPartnershipOrCommonTrustFund : Bool
  dependent : Bool
  earnedDollars : Int
  deriving Repr, FromJson, ToJson

def ZeroDeduction (x : Deduction) :=
  (x.filing = .mfs ∧ x.spouseOrRdpItemizes) ∨ x.ineligibleAlien ∨
  x.shortPeriodAfterAccountingChange ∨ x.estateTrustPartnershipOrCommonTrustFund

def standardFull (x : Deduction) :=
  if California.narrow x.filing then lower2025 else upper2025

def deduction (x : Deduction) : Outcome Int :=
  if !x.electStandard then .outside
  else if (x.filing == .mfs && x.spouseOrRdpItemizes) || x.ineligibleAlien ||
      x.shortPeriodAfterAccountingChange || x.estateTrustPartnershipOrCommonTrustFund then
    .special 0
  else if x.dependent then .special (min (standardFull x) (max 1350 (x.earnedDollars+450)))
  else .ordinary (standardFull x)

def StandardAmount (x : Deduction) (y : Outcome Int) :=
  let cap : Int := if x.filing = .single ∨ x.filing = .mfs then 5706 else 11412
  let limited := if x.earnedDollars < 900 then 1350
    else if x.earnedDollars + 450 < cap then x.earnedDollars + 450 else cap
  (¬x.electStandard ∧ y = .outside) ∨
  (x.electStandard ∧
    ((ZeroDeduction x ∧ y = .special 0) ∨
     (¬ZeroDeduction x ∧
       ((x.dependent ∧ y = .special limited) ∨ (¬x.dependent ∧ y = .ordinary cap)))))

theorem deduction_exact (x : Deduction) (y : Outcome Int) :
    deduction x = y ↔ StandardAmount x y := by
  have h : standardFull x = (if x.filing = .single ∨ x.filing = .mfs then 5706 else 11412) := by
    cases q : x.filing <;> simp [standardFull,California.narrow,q,cpi_2025]
  have cap : standardFull x ≥ 1350 := by rw [h]; split <;> decide
  have amount : min (standardFull x) (max 1350 (x.earnedDollars+450)) =
      (if x.earnedDollars < 900 then 1350
       else if x.earnedDollars + 450 < standardFull x then x.earnedDollars + 450 else standardFull x) := by
    split
    · omega
    · split <;> omega
  simp only [deduction,StandardAmount,← h,← amount,ZeroDeduction]
  grind

open TaxCode.Individual in
theorem same_standard (h : Household) (d : Bool) (extra : Nat) :
    let x : Deduction := ⟨h.filing,true,false,false,false,false,
      h.canBeClaimedAsDependent || d, h.wages + h.seIncome - A.halfSeTax h + extra⟩
    deduction x = if x.dependent then .special (California.standard h d extra)
        else .ordinary (California.standard h d extra) := by
  simp [deduction,standardFull,cpi_2025,California.standard]
  grind

def standard := rule StandardAmount deduction deduction_exact
  ⟨.single,true,false,false,false,false,true,901⟩

end TaxLaw.CheckCaliforniaSource
