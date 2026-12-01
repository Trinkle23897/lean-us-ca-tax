import TaxLaw.PredecessorActs
import TaxLaw.StatutoryCheck

/-!
Historical amounts retained by Cal. Rev. & Tax. Code §§18039(b), 24962(c,d).
Inputs describe a California transaction and its actual regular tax or income
year. Assume the historical statute and its corresponding earlier provisions
governed that taxpayer (§§17024, 17031, 23051, 23055). A carryover is a basis
*at acquisition*. For a 2025 disposition, subsequent adjustments are separate.
Amounts are whole US dollars. Percentages are exact basis points.

The 1957 enactment writes §25071(d,e,f). The 1954 law instead numbered
§§25071d, e, f separately. Every positive §24962(c) amount below is special
and conditional on this correspondence. Section 25071m is unambiguous.
-/
namespace TaxLaw.HistoricalBasis
open StatutoryCheck (Outcome)
open ExchangeGainLaw (acts earlyCorp readDate)
open Lean (ToJson FromJson)

structure Acquisition where
  yearStart : Nat
  date : Nat
  deriving Repr, ToJson, FromJson

def Acquisition.valid (p : Acquisition) :=
  (readDate p.yearStart).valid && (readDate p.date).valid &&
  p.yearStart ≤ p.date && p.date < p.yearStart + 10000

def Acquisition.outOfPeriod (p : Acquisition) :=
  p.yearStart ≥ 19550101 || p.date ≤ 19130228

inductive Source
  | personal (sectionNumber : Nat)
  | letteredExchange | letteredReorganization | letteredContribution | stockRight
  deriving Repr, DecidableEq, ToJson, FromJson

/-- 1955 ch.939 §46 and ch.938 §36 use a year-start test for the transition.
§24962(d) has its own, narrower acquisition-day test. -/
def carry (p : Acquisition) (authority : Source) (amount : Nat) : Outcome Nat :=
  if !p.valid then .needs "Verify acquisition day and tax or income year"
  else if p.yearStart ≥ 19550101 then .outside
  else
    let value := match authority with
      | .personal k => acts true ⟨.state1954, k, p.yearStart, p.date, amount⟩
      | .stockRight => earlyCorp (.rightsBefore1955 p.date amount)
      | _ => earlyCorp (.corporate1954 true p.date amount)
    match value.join with
    | none => .outside
    | some n => match authority with
      | .personal _ | .stockRight => .ordinary n
      | _ => .special n

theorem personal_entry (p : Acquisition) (k n : Nat) (h : p.valid) :
    carry p (.personal k) n = .ordinary n ↔
      p.yearStart < 19550101 ∧ p.date ≥ 19130301 ∧
      k ∈ [17747,17751,17755,17756,17757,17758,17788] := by
  have v := h
  simp [Acquisition.valid] at v
  have feb := ExchangeGainLaw.after_february p.date v.1.1.2
  simp [carry, h, acts, ExchangeGainLaw.legalDates, Disposition.former, v.1, feb]
  grind

theorem company_entry (p : Acquisition) (s : Source) (n : Nat)
    (v : p.valid)
    (company : s = .letteredExchange ∨ s = .letteredReorganization ∨ s = .letteredContribution) :
    carry p s n = .special n ↔ p.yearStart < 19550101 ∧ p.date ≥ 19130301 := by
  have h := v
  simp [Acquisition.valid] at h
  have feb := ExchangeGainLaw.after_february p.date h.1.1.2
  rcases company with rfl | rfl | rfl <;>
    simp [carry, v, earlyCorp, ExchangeGainLaw.originOK, Disposition.earlierCompany, h.1.1.2, feb] <;>
    grind

theorem corporate_right_entry (p : Acquisition) (n : Nat) (v : p.valid) :
    carry p .stockRight n = .ordinary n ↔ 19130301 ≤ p.date ∧ p.date ≤ 19541231 := by
  have h := v
  simp [Acquisition.valid] at h
  have feb := ExchangeGainLaw.after_february p.date h.1.1.2
  have dec : p.date < 19550101 ↔ p.date ≤ 19541231 := by
    have a := h.1.1.2
    simp only [readDate, California.Date.valid, Bool.and_eq_true, decide_eq_true_eq] at a
    obtain ⟨⟨⟨⟨_, positiveMonth⟩, lastMonth⟩, positiveDay⟩, bound⟩ := a
    have ml : 1 ≤ p.date % 10000 / 100 := of_decide_eq_true positiveMonth
    have mh : p.date % 10000 / 100 ≤ 12 := of_decide_eq_true lastMonth
    have dl : 1 ≤ p.date % 100 := of_decide_eq_true positiveDay
    constructor
    · intro hbefore
      by_cases prev : p.date < 19550000
      · by_cases decMonth : p.date % 10000 / 100 = 12
        · simp [decMonth] at bound
          omega
        · omega
      · omega
    · omega
  simp [carry, v, earlyCorp, ExchangeGainLaw.originOK, Disposition.earlierCompany, h.1.1.2, feb, dec]
  grind

inductive Holder
  | individual | corporationChapter2 | corporationChapter3
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Only noncash property received in the exchange. Additional property is
assigned its own FMV. Assumed liabilities and property taken subject to debt
both reduce basis, even when the debt does not trigger gain recognition. -/
structure Exchange where
  priorBasis : Nat
  mainFMV : Nat
  cash : Nat
  otherFMV : Nat
  debtRelieved : Nat
  deriving Repr, ToJson, FromJson

def gain (x : Exchange) (debtCountsAsMoney : Bool) :=
  let extra := x.cash + x.otherFMV
  let limit := if debtCountsAsMoney then extra + x.debtRelieved else extra
  min limit (x.mainFMV + extra + x.debtRelieved - x.priorBasis)

/-- A signed adjustment prevents truncation when cash or debt exceeds prior basis. -/
def replacement (x : Exchange) (recognizedNet : Int) :=
  (x.priorBasis : Int) + recognizedNet - x.cash - x.debtRelieved - x.otherFMV

def issuerBasis (x : Exchange) (debtCountsAsMoney : Bool) :=
  x.priorBasis + gain x debtCountsAsMoney

theorem allocate_exchange (x : Exchange) (recognized : Int) :
    replacement x recognized + x.otherFMV + x.cash + x.debtRelieved =
      x.priorBasis + recognized := by
  unfold replacement
  omega

theorem reconcile_controlled (x : Exchange) (debtCounts : Bool)
    (h : 0 ≤ replacement x (gain x debtCounts)) :
    (replacement x (gain x debtCounts)).toNat + x.cash + x.otherFMV + x.debtRelieved =
      issuerBasis x debtCounts := by
  unfold replacement issuerBasis at *
  omega

theorem no_debt_gain (x : Exchange) (h : x.debtRelieved = 0) :
    0 ≤ replacement x (gain x false) ∧
    issuerBasis x false =
      max x.priorBasis (min (x.mainFMV + x.cash + x.otherFMV) (x.priorBasis + x.cash + x.otherFMV)) := by
  simp [gain, issuerBasis, replacement, h]
  omega

/-- Immediate voting power and percentage by count of the sole nonvoting
class, if any. Multiple transferors additionally satisfy the proportionality
test, counting liabilities as stock to the extent provided by §17676/§25031e. -/
structure Ownership where
  votingBP : Nat
  otherClassBP : Option Nat
  deriving Repr, ToJson, FromJson

def Ownership.controls (o : Ownership) :=
  o.votingBP ≤ 10000 && o.otherClassBP.all (· ≤ 10000) &&
  Reorg.controls o.votingBP o.otherClassBP.toList

inductive Plan
  | statutoryMergerOrConsolidation
  | onlyVotingStockForControl (ownership : Ownership)
  | onlyVotingStockForAssets (substantiallyAll : Bool)
  | transferAssets (retainedByTransferorOrShareholders : Ownership)
  | recapitalization | mereChangeOfIdentityFormOrPlace
  deriving Repr, ToJson, FromJson

/-- §§17679, 25036. For the voting-stock acquisition branch the single
voting class has equal votes per share. Liabilities alone are disregarded
in determining whether voting stock is the sole consideration there. -/
def Plan.reorganization : Plan → Bool
  | .onlyVotingStockForControl o | .transferAssets o => o.controls
  | .onlyVotingStockForAssets all => all
  | _ => true

/-- A voting-stock-only plan and boot may describe different legs. -/
def Plan.needsBootReview (r : Plan) (q : Exchange) :=
  match r with
  | .onlyVotingStockForAssets .. | .onlyVotingStockForControl .. => q.cash + q.otherFMV != 0
  | _ => false

inductive CourtProceeding
  | receivershipForeclosureOrSimilar | nationalBankruptcy77BOrChapterX | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ExchangeKind
  | likeKind (oldUse newUse : Disposition.Use) (sameKind excludedInventoryOrFinancialAsset : Bool)
  | sameIssuerStock (oldPreferred newPreferred : Bool)
  | planSecurities (plan : Plan) (bothIssuersParties : Bool)
  | surrenderedInsolventSecurities (proceeding : CourtProceeding) (railroad77m : Bool)
      (courtApprovedPlan issuerImplementsPlan : Bool)
  | propertyForIssuerSecurities (immediate : Ownership) (transferors : Nat)
      (substantiallyProportionate : Bool)
  deriving Repr, ToJson, FromJson

private def held (u : Disposition.Use) := u == .productive || u == .investment

def ExchangeKind.qualifies : ExchangeKind → Bool
  | .likeKind a b same excluded => same && !excluded && held a && held b
  | .sameIssuerStock old new => old == new
  | .planSecurities plan parties => parties && plan.reorganization
  | .surrenderedInsolventSecurities proceeding railroad approved issuer =>
    proceeding != .other && !railroad && approved && issuer
  | .propertyForIssuerSecurities o count proportionate =>
    o.controls && (count == 1 || (count ≥ 2 && proportionate))

def ExchangeKind.controlled : ExchangeKind → Bool
  | .propertyForIssuerSecurities .. => true
  | _ => false

/-- Foreign corporations need advance clearance for the covered exchanges
after the day in §17685 or §25038. -/
def clearanceDate : Holder → Nat
  | .individual => 19350613
  | .corporationChapter2 => 19280101
  | .corporationChapter3 => 19370101

inductive Recipient
  | exchangerMain | exchangerOther | issuingCorporation
  deriving Repr, DecidableEq, ToJson, FromJson

/-- 'bonaFideBusiness' requires a business purpose, no principal purpose
of avoiding state tax and satisfaction of any statutory burden of proof. -/
inductive DebtPurpose
  | bonaFideBusiness | principalTaxAvoidance | otherNonbusiness | unknown
  deriving Repr, DecidableEq, ToJson, FromJson

structure Transaction where
  exchanger : Holder
  acquisition : Acquisition
  kind : ExchangeKind
  amounts : Exchange
  debtPurpose : DebtPurpose := .unknown
  foreignParty : Bool
  ftbAcceptedNoAvoidanceBeforeExchange : Option Bool := none
  deriving Repr, ToJson, FromJson

/-- A single previously held lot. Only the controlled issuer issues its
own securities; its §25071f basis is separate. Both parties have the
same year start here. The recorded value of debt relief is included in gross
consideration. Gain character is immaterial to this basis computation.
§§17674–78, 17681–86, 17747, 25031a,b,c,e,i, 25032, 25034, 25037–41, 25071d,f.
-/
def exchange (x : Transaction) (which : Recipient) : Outcome Nat :=
  let p := x.acquisition
  let q := x.amounts
  let foreignCheck := match x.kind with
    | .planSecurities .. | .propertyForIssuerSecurities .. =>
      x.foreignParty && p.date > clearanceDate x.exchanger
    | _ => false
  let debtCounts := x.debtPurpose != .bonaFideBusiness
  let main := replacement q (gain q debtCounts)
  let s := if x.exchanger == .individual then Source.personal 17747 else .letteredExchange
  let votingReview := match x.kind with
    | .planSecurities plan _ => plan.needsBootReview q
    | _ => false
  if p.outOfPeriod || !x.kind.qualifies then .outside
  else if votingReview then .needs "Check the voting-stock-only acquisition and boot"
  else if foreignCheck && x.ftbAcceptedNoAvoidanceBeforeExchange != some true then
    .needs "Foreign corporation and advance no-avoidance clearance"
  else if q.debtRelieved > 0 && (!x.kind.controlled || x.debtPurpose == .unknown) then
    .needs "Liability recognition, business purpose and tax-avoidance evidence"
  else if main < 0 then .needs "Liability relief and any additional recognized gain"
  else match which with
    | .exchangerMain => carry p s main.toNat
    | .exchangerOther => carry p s q.otherFMV
    | .issuingCorporation =>
      if x.kind.controlled && p.date > 19201231 then
        carry p .letteredContribution (issuerBasis q debtCounts)
      else .outside

theorem issuer_excluded_from_exchange (x : Transaction) (n : Nat)
    (h : exchange x .issuingCorporation = .special n) :
    x.kind.controlled ∧ x.acquisition.date > 19201231 ∧ x.kind.qualifies := by
  unfold exchange at h
  grind

def transfer1954 : Transaction :=
  { exchanger := .individual, foreignParty := false, acquisition := ⟨19540101,19540701⟩
    kind := .propertyForIssuerSecurities ⟨10000,none⟩ 1 false
    amounts := ⟨10000,14000,2000,0,0⟩ }

/-- Independent bounds for a domestic sole transferor with immediate
control. The larger of the old basis and the capped value passes to the
issuer. Removing cash and the FMV of other property gives the holder's
new stock basis. -/
theorem both_sides (p : Acquisition) (o : Ownership) (q : Exchange)
    (h : p.valid) (period : p.yearStart < 19550101) (after1920 : p.date ≥ 19210101)
    (control : o.controls) (debtFree : q.debtRelieved = 0) :
    let t := {transfer1954 with
      acquisition := p, amounts := q,
      kind := .propertyForIssuerSecurities o 1 false}
    let extra := q.cash + q.otherFMV
    let issuer := max q.priorBasis (min (q.mainFMV + extra) (q.priorBasis + extra))
    exchange t .issuingCorporation = .special issuer ∧
      exchange t .exchangerMain = .ordinary (issuer - extra) := by
  have bounds := no_debt_gain q debtFree
  have same : gain q true = gain q false := by simp [gain, debtFree]
  have normal (n : Nat) : carry p (.personal 17747) n = .ordinary n :=
    (personal_entry p 17747 n h).2 ⟨period, by omega, by simp⟩
  have issuer (n : Nat) : carry p .letteredContribution n = .special n :=
    (company_entry p .letteredContribution n h (by simp)).2 ⟨period, by omega⟩
  have main := reconcile_controlled q false bounds.1
  have dn : (DebtPurpose.unknown != .bonaFideBusiness) = true := by decide +kernel
  have eligible : p.outOfPeriod = false := by simp [Acquisition.outOfPeriod]; omega
  have inBudget : ¬replacement q (gain q false) < 0 := by omega
  simp [exchange, transfer1954, ExchangeKind.controlled, ExchangeKind.qualifies, control,
    eligible, debtFree, dn, same, normal, issuer, inBudget, show p.date > 19201231 by omega, issuerBasis]
  simp only [issuerBasis, debtFree] at main bounds
  omega

theorem land_for_shares_and_cash :
    gain transfer1954.amounts false = 2000 ∧
    exchange transfer1954 .exchangerMain = .ordinary 10000 ∧
    exchange transfer1954 .issuingCorporation = .special 12000 := by decide +kernel

theorem control_boundaries :
    (ExchangeKind.propertyForIssuerSecurities ⟨8000,some 8000⟩ 1 false).qualifies ∧
    ¬(ExchangeKind.propertyForIssuerSecurities ⟨7999,none⟩ 1 false).qualifies ∧
    ¬(ExchangeKind.propertyForIssuerSecurities ⟨10000,some 7999⟩ 1 false).qualifies ∧
    ¬(ExchangeKind.propertyForIssuerSecurities ⟨10000,none⟩ 2 false).qualifies := by decide +kernel

theorem debt_and_noncash :
    let t := {transfer1954 with amounts := ⟨10000,14000,1000,2000,3000⟩}
    exchange {t with debtPurpose := .bonaFideBusiness} .exchangerMain = .ordinary 7000 ∧
    exchange {t with debtPurpose := .bonaFideBusiness} .exchangerOther = .ordinary 2000 ∧
    exchange {t with debtPurpose := .principalTaxAvoidance} .exchangerMain = .ordinary 10000 :=
  by decide +kernel

theorem alternate_exchanges :
    let t := {transfer1954 with kind := .likeKind .investment .productive true false}
    let c := {t with exchanger := .corporationChapter2}
    exchange t .exchangerMain = .ordinary 10000 ∧
    exchange {t with kind := .likeKind .personal .investment true false} .exchangerMain = .outside ∧
    exchange {t with kind := .sameIssuerStock true false} .exchangerMain = .outside ∧
    exchange {c with
      kind := .surrenderedInsolventSecurities .nationalBankruptcy77BOrChapterX false true true}
      .exchangerMain = .special 10000 ∧
    exchange {c with
      kind := .surrenderedInsolventSecurities .nationalBankruptcy77BOrChapterX true true true}
      .exchangerMain = .outside := by decide +kernel

/-- §§17673, 25031g. Securities-only distribution in liquidation for
surrendered securities, under an SEC order under the 1935 Holding Company
Act. §§17754 and 25071p independently set the later basis. They are not
in the preserved list. §25071l takes a subsidiary liquidation out of d. -/
def utilitySecurities (p : Acquisition) (holder : Holder) (secOrderDay : Nat)
    (orderDependsOnPost1938Amendment completeLiquidation25071l : Bool)
    (surrenderedBasis : Nat) : Outcome Nat :=
  if p.outOfPeriod then .outside
  else if !(readDate secOrderDay).valid || secOrderDay < 19350826 || secOrderDay > p.date then
    .needs "Check the SEC order under the Public Utility Holding Company Act of 1935"
  else if holder == .individual then
    if orderDependsOnPost1938Amendment then .outside
    else if p.date ≥ 19390101 then .needs "Check §17754 against the preserved §17747"
    else carry p (.personal 17747) surrenderedBasis
  else if completeLiquidation25071l then .outside
  else if p.date ≥ 19430101 then .needs "Check §25071p against the preserved §25071d"
  else carry p .letteredExchange surrenderedBasis

theorem utility_exceptions :
    utilitySecurities ⟨19380101,19381231⟩ .individual 19381201 false false 900 =
      .ordinary 900 ∧
    utilitySecurities ⟨19390101,19390101⟩ .individual 19381201 false false 900 =
      .needs "Check §17754 against the preserved §17747" ∧
    utilitySecurities ⟨19420101,19421231⟩ .corporationChapter2 19421201 true false 900 =
      .special 900 ∧
    utilitySecurities ⟨19420101,19421231⟩ .corporationChapter2 19421201 true true 900 =
      .outside := by decide +kernel

theorem transition_dates :
    let fiscal : Acquisition := ⟨19540701,19550101⟩
    carry fiscal (.personal 17747) 500 = .ordinary 500 ∧
    carry fiscal .letteredExchange 500 = .special 500 ∧
    carry fiscal .stockRight 500 = .outside ∧
    carry ⟨19550101,19550101⟩ (.personal 17747) 500 = .outside ∧
    carry ⟨19540101,19541231⟩ .stockRight 500 = .ordinary 500 ∧
    carry ⟨19540101,19541231⟩ (.personal 17789) 500 = .outside := by decide +kernel

/-- The recognition record concerns the transferor, using the law of
the transfer year. A recognized loss reduces transferee basis. -/
def transferred (p : Acquisition) (authority : Source) (prior : Nat)
    (reportedGainLessLoss : Option Int) : Outcome Nat :=
  match reportedGainLessLoss with
  | none => .needs "Transferor's recognized gain or loss in the transfer year"
  | some change =>
    if (prior : Int) + change < 0 then .needs "Transferor's basis and recognized loss"
    else carry p authority ((prior : Int) + change).toNat

theorem full_transferor_adjustment (p : Acquisition) (prior : Nat) (delta : Int)
    (nonnegative : 0 ≤ (prior : Int) + delta) (s : Source) :
    ∃ n : Nat, (n : Int) - prior = delta ∧ transferred p s prior (some delta) = carry p s n := by
  refine ⟨((prior : Int) + delta).toNat, ?_, ?_⟩
  · omega
  · simp [transferred, show ¬(prior : Int) + delta < 0 by omega]

/-- §25071e. The former owners' immediate retention test applies only
to income years beginning before January 1, 1936. -/
structure ReorganizationReceipt where
  plan : Plan
  retainedInterestOrControlBP : Option Nat
  receivesPartyStockOrSecurities : Bool
  issuesOwnStockOrSecurities : Bool
  deriving Repr, ToJson, FromJson

def inReorganization (p : Acquisition) (r : ReorganizationReceipt)
    (prior : Nat) (net : Option Int) : Outcome Nat :=
  if p.outOfPeriod || !r.plan.reorganization || (r.receivesPartyStockOrSecurities && !r.issuesOwnStockOrSecurities)
      || p.date ≤ 19171231 then .outside
  else
    let received := transferred p .letteredReorganization prior net
    if p.yearStart ≥ 19360101 then received
    else match r.retainedInterestOrControlBP with
      | none => .needs "Immediate interest or control of the same persons"
      | some bp =>
        if bp > 10000 then .needs "Interest or control percentage"
        else if bp ≥ 5000 then received
        else .outside

/-- §§25031d, 25032–34. A domestic corporate transferor conveys a single
asset to another reorganization party for that party's securities plus boot.
Boot distributed pursuant to the plan is removed from the recognition cap. -/
def retainedBootGain (x : Exchange) (distributedUnderPlan : Nat) :=
  min (gain x false) (x.cash + x.otherFMV - distributedUnderPlan)

def corporatePlanTransfer (p : Acquisition) (r : ReorganizationReceipt)
    (x : Exchange) (distributedUnderPlan : Nat) (which : Recipient) : Outcome Nat :=
  if p.outOfPeriod || !r.plan.reorganization || !r.issuesOwnStockOrSecurities then .outside
  else if r.plan.needsBootReview x then .needs "Check the voting-stock-only acquisition and boot"
  else if x.debtRelieved != 0 || distributedUnderPlan > x.cash + x.otherFMV then
    .needs "Check liabilities and boot distributed under the plan"
  else
    let recognized := retainedBootGain x distributedUnderPlan
    match which with
    | .issuingCorporation => inReorganization p r x.priorBasis (some recognized)
    | .exchangerOther => carry p .letteredExchange x.otherFMV
    | .exchangerMain =>
      let n := replacement x recognized
      if n < 0 then .needs "Check the basis remaining after the distribution"
      else carry p .letteredExchange n.toNat

theorem distributed_boot (x : Exchange) :
    retainedBootGain x (x.cash + x.otherFMV) = 0 ∧
    retainedBootGain x 0 = gain x false := by
  simp [retainedBootGain, gain]

def merger : ReorganizationReceipt :=
  ⟨.statutoryMergerOrConsolidation, none, false, true⟩

theorem corporate_merger :
    let day : Acquisition := ⟨19540101,19540501⟩
    let transfer : Exchange := ⟨50000,75000,10000,0,0⟩
    corporatePlanTransfer day merger transfer 8000 .issuingCorporation = .special 52000 ∧
    corporatePlanTransfer day merger transfer 8000 .exchangerMain = .special 42000 ∧
    corporatePlanTransfer day merger transfer 10000 .issuingCorporation = .special 50000 :=
  by decide +kernel

theorem retained_control_and_party_stock :
    let r := {merger with retainedInterestOrControlBP := some 4999}
    let p : Acquisition := ⟨19350701,19360201⟩
    inReorganization p r 300 (some 5) = .outside ∧
    inReorganization p {r with retainedInterestOrControlBP := some 5000} 300 (some 5) = .special 305 ∧
    inReorganization ⟨19360101,19360201⟩ r 300 (some 5) = .special 305 ∧
    inReorganization ⟨19540101,19541120⟩
      {r with receivesPartyStockOrSecurities := true, issuesOwnStockOrSecurities := false}
      300 (some 5) = .outside := by decide +kernel

theorem reorganization_eligibility (p : Acquisition) (r : ReorganizationReceipt)
    (b retained : Nat) (change : Int) (valid : p.valid) (year : p.yearStart < 19550101)
    (date : 19180101 ≤ p.date) (record : r.retainedInterestOrControlBP = some retained)
    (percent : retained ≤ 10000) (nonnegative : 0 ≤ (b : Int) + change) :
    inReorganization p r b (some change) = .special ((b : Int) + change).toNat ↔
      r.plan.reorganization ∧ (r.receivesPartyStockOrSecurities → r.issuesOwnStockOrSecurities) ∧
      (p.yearStart ≥ 19360101 ∨ retained ≥ 5000) := by
  have eligible : p.outOfPeriod = false := by simp [Acquisition.outOfPeriod]; omega
  have pay (n : Nat) : carry p .letteredReorganization n = .special n :=
    (company_entry p .letteredReorganization n valid (by simp)).2 ⟨year, by omega⟩
  simp [inReorganization, eligible, record, transferred, pay,
    show ¬(b : Int) + change < 0 by omega, show ¬p.date ≤ 19171231 by omega,
    show ¬retained > 10000 by omega]
  grind

/-- §25071f(2), for paid-in surplus or a contribution to corporate capital. -/
def capitalContribution (p : Acquisition) (prior : Nat) (net : Option Int) : Outcome Nat :=
  if p.outOfPeriod || p.date ≤ 19201231 then .outside else transferred p .letteredContribution prior net

theorem capital_receipt_cut :
    capitalContribution ⟨19200101,19201231⟩ 7500 (some 0) = .outside ∧
    capitalContribution ⟨19210101,19210101⟩ 7500 (some 0) = .special 7500 ∧
    capitalContribution ⟨19540101,19540701⟩ 7500 none =
      .needs "Transferor's recognized gain or loss in the transfer year" := by decide +kernel

/-- The ratio must follow the historical allocation rule. Unknown ratios
and fractional dollars need separate evidence; no default FMV convention. -/
structure Portion where
  numerator : Nat
  denominator : Nat
  deriving Repr, ToJson, FromJson

def allocated (pool : Nat) (r : Portion) : Option Nat :=
  let total := pool * r.numerator
  if r.denominator > 0 && r.numerator ≤ r.denominator && total % r.denominator == 0 then
    some (total / r.denominator)
  else none

theorem exact_allocation (pool n : Nat) (r : Portion) (h : allocated pool r = some n) :
    n * r.denominator = pool * r.numerator ∧ pool - n + n = pool := by
  simp [allocated] at h
  obtain ⟨⟨⟨hd, hn⟩, hr⟩, rfl⟩ := h
  have he := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hr)
  have hl := Nat.mul_le_mul_left pool hn
  rw [← he] at hl
  have hb := Nat.le_of_mul_le_mul_right hl hd
  exact ⟨he, by omega⟩

/-- §17751. Article 4 must leave the acquisition basis undetermined. -/
def partnershipReceipt (p : Acquisition) (otherArticle4Basis : Bool)
    (prior : Nat) (net : Option Int) : Outcome Nat :=
  if p.outOfPeriod || otherArticle4Basis then .outside else transferred p (.personal 17751) prior net

def partnershipInKind (p : Acquisition) (partnerOutsideBasis : Nat)
    (properlyAllocable : Option Portion) : Outcome Nat :=
  if p.outOfPeriod then .outside else match properlyAllocable.bind (allocated partnerOutsideBasis) with
  | none => .needs "Properly allocable share of the partner's outside basis"
  | some n => carry p (.personal 17751) n

theorem partnership_inside_and_outside :
    let day : Acquisition := ⟨19540101,19540901⟩
    partnershipReceipt day false 15000 (some (-1000)) = .ordinary 14000 ∧
    partnershipReceipt day true 15000 (some (-1000)) = .outside ∧
    partnershipInKind day 12000 (some ⟨1,3⟩) = .ordinary 4000 ∧
    allocated 10 ⟨1,3⟩ = none ∧ allocated 10 ⟨0,0⟩ = none := by decide +kernel

/-- New stock under §17689/§17788. 1952 ch.5 §4 starts with taxable years
after 1951. The duplicate home provision became §17789 in 1953 ch.135 §4. -/
structure StockDistribution where
  date : Acquisition
  plan : Plan
  bothCompaniesParties : Bool
  sharesOfAnotherCompany : Bool
  preferred : Bool
  surrenderedOldStock : Bool
  allIntendedActiveBusiness : Bool
  principalDistributionDevice : Bool
  adjustedOldBasis : Nat
  newShareByRegulation : Option Portion
  deriving Repr, ToJson, FromJson

def distributedStock (x : StockDistribution) : Outcome Nat :=
  if x.date.outOfPeriod || x.date.yearStart < 19520101 || !x.plan.reorganization || !x.bothCompaniesParties ||
      !x.sharesOfAnotherCompany || x.preferred || x.surrenderedOldStock then .outside
  else if !x.allIntendedActiveBusiness || x.principalDistributionDevice then
    .needs "Section 17689 exception to nonrecognition. Check taxable distribution basis"
  else match x.newShareByRegulation.bind (allocated x.adjustedOldBasis) with
    | none => .needs "Historical FTB regulation and exact allocation between old and new stock"
    | some n => carry x.date (.personal 17788) n

def distributedOriginal (x : StockDistribution) (old : Acquisition) : Outcome Nat :=
  if old.date > x.date.date then .needs "Original shares must predate the distribution"
  else match distributedStock x with
  | .ordinary n => carry old (.personal 17788) (x.adjustedOldBasis - n)
  | value => value

theorem spin_distribution :
    let x : StockDistribution := ⟨⟨19530101,19530901⟩, .transferAssets ⟨10000,none⟩,
      true,true,false,false,true,false,12000,some ⟨1,4⟩⟩
    distributedStock x = .ordinary 3000 ∧
    distributedOriginal x ⟨19500101,19500309⟩ = .ordinary 9000 ∧
    distributedStock {x with preferred := true} = .outside ∧
    distributedStock {x with principalDistributionDevice := true} =
      .needs "Section 17689 exception to nonrecognition. Check taxable distribution basis" :=
  by decide +kernel

/-- Rights distributed by the issuer to its shareholder. No earlier claim
means no assertion by refund, credit, or otherwise. An unavailable record
is distinct from a known absence of a claim. -/
inductive RightHistory
  | unsold
  | sold (saleDay : Nat) (entireProceedsInSaleYearGross : Bool) (firstClaim : Option Nat)
  | unknown
  deriving Repr, ToJson, FromJson

structure Rights where
  holder : Holder
  original : Acquisition
  acquisition : Acquisition
  oldAdjustedApartFromRights : Nat
  rightFMVAtReceipt : Nat
  incomeWithinSixteenthAmendment : Option Bool
  shareByRegulation : Option Portion
  history : RightHistory
  deriving Repr, ToJson, FromJson

def taxableFMVCut : Holder → Nat
  | .individual => 19350101
  | .corporationChapter2 => 19280101
  | .corporationChapter3 => 19370101

def oldSaleYearCut (h : Holder) := if h == .individual then 19410101 else 19430101
def exclusionClaimCut (h : Holder) := if h == .individual then 19410719 else 19430507

def exclusionBar (x : Rights) : Option Bool :=
  let old := x.acquisition.yearStart < oldSaleYearCut x.holder
  match x.history with
  | .unsold => some false
  | .unknown => if old then none else some false
  | .sold day all claim =>
    if !(readDate day).valid || day < x.acquisition.date ||
        claim.any (fun c => !(readDate c).valid || c < day) then none
    else some (old && all && !claim.any (· < exclusionClaimCut x.holder))

/-- First two effects report the old-share balance at distribution and
the right's acquisition basis. In the third, no part of the sale proceeds
can be excluded. §24962(d) does not itself carry the old stock. -/
inductive RightEffect
  | allocated (oldBalance rightBasis : Nat)
  | taxableAtMarket (oldBalance rightBasis : Nat)
  | noExclusion (stockApartFromRights : Nat) (carriedPersonalStock : Option Nat)
  deriving Repr, DecidableEq, ToJson

private def asRight (x : Rights) (oldSection : Nat) (n : Nat)
    (showBalance : Nat → RightEffect) : Outcome RightEffect :=
  let source := if x.holder == .individual then Source.personal oldSection else .stockRight
  match carry x.acquisition source n with
  | .ordinary amount => .ordinary (showBalance amount)
  | .special amount => .special (showBalance amount)
  | .outside => .outside
  | .needs reason => .needs reason

/-- §§17755–57 and §25071m(1)–(3), with the full-inclusion rule first. -/
def stockRights (x : Rights) : Outcome RightEffect :=
  let p := x.acquisition
  let personal := x.holder == .individual
  let b := x.oldAdjustedApartFromRights
  if !p.valid || !x.original.valid || x.original.date > p.date then
    .needs "Check dates of original shares and distributed rights"
  else if p.outOfPeriod || (!personal && p.date ≥ 19550101) then .outside
  else match exclusionBar x with
  | none => .needs "Verify sale, proceeds and earliest claim record"
  | some true =>
    let personalStock := if personal then
        match carry x.original (.personal 17757) b with
        | .ordinary n => some n
        | _ => none
      else none
    .special (.noExclusion b personalStock)
  | some false =>
    let early := p.date < taxableFMVCut x.holder
    let post1936 := p.yearStart ≥ 19370101
    if (early || post1936) && x.incomeWithinSixteenthAmendment.isNone then
      .needs "Income status under the Sixteenth Amendment"
    else if early && x.incomeWithinSixteenthAmendment == some true then
      asRight x 17756 x.rightFMVAtReceipt (.taxableAtMarket b)
    else if post1936 && x.incomeWithinSixteenthAmendment == some true then .outside
    else match x.shareByRegulation.bind (allocated b) with
    | none => .needs "Historical FTB allocation between shares and rights"
    | some n => asRight x 17755 n (.allocated (b - n))

/-- §18039(b) checks the old shares' own acquisition day. §24962(d)
addresses the rights, not a second claim on the underlying shares. -/
def underlyingStock (x : Rights) : Outcome Nat :=
  if x.holder != .individual then .outside
  else match stockRights x with
  | .ordinary (.allocated old _) => carry x.original (.personal 17755) old
  | .ordinary (.taxableAtMarket old _) => carry x.original (.personal 17756) old
  | .special (.noExclusion _ (some n)) => .special n
  | .needs why => .needs why
  | _ => .outside

theorem strict_claim_deadline (x : Rights) (sale claimed : Nat)
    (history : x.history = .sold sale true (some claimed))
    (ds : (readDate sale).valid) (dc : (readDate claimed).valid)
    (hs : x.acquisition.date ≤ sale) (hc : sale ≤ claimed) :
    exclusionBar x = some true ↔
      x.acquisition.yearStart < oldSaleYearCut x.holder ∧
      claimed ≥ exclusionClaimCut x.holder := by
  simp [exclusionBar, history, ds, dc]
  omega

theorem early_taxable_right (x : Rights) (valid : x.acquisition.valid) (original : x.original.valid)
    (order : x.original.date ≤ x.acquisition.date)
    (first : x.acquisition.date ≥ 19130301) (early : x.acquisition.date < taxableFMVCut x.holder)
    (income : x.incomeWithinSixteenthAmendment = some true) (bar : exclusionBar x = some false) :
    stockRights x = .ordinary (.taxableAtMarket x.oldAdjustedApartFromRights x.rightFMVAtReceipt) := by
  have old := valid
  simp [Acquisition.valid] at old
  have cut : taxableFMVCut x.holder ≤ 19370101 := by cases x.holder <;> decide +kernel
  have eligible : x.acquisition.outOfPeriod = false := by simp [Acquisition.outOfPeriod]; omega
  have personal := (personal_entry x.acquisition 17756 x.rightFMVAtReceipt valid).2
    ⟨by omega, first, by simp⟩
  have company := (corporate_right_entry x.acquisition x.rightFMVAtReceipt valid).2 ⟨first, by omega⟩
  simp [stockRights, valid, original, eligible, show ¬x.original.date > x.acquisition.date by omega,
    show ¬x.acquisition.date ≥ 19550101 by omega, bar, income, early, asRight]
  by_cases who : x.holder = .individual <;> simp [who, personal, company]

def rights1930 : Rights :=
  ⟨.individual,⟨19290101,19290801⟩,⟨19300101,19300901⟩,4000,800,some true,some ⟨1,10⟩,.unsold⟩

theorem taxable_rights_differ_by_holder :
    stockRights rights1930 = .ordinary (.taxableAtMarket 4000 800) ∧
    stockRights {rights1930 with holder := .corporationChapter2} = .ordinary (.allocated 3600 400) ∧
    stockRights {rights1930 with holder := .corporationChapter3} = .ordinary (.taxableAtMarket 4000 800) ∧
    stockRights {rights1930 with acquisition := ⟨19350101,19350101⟩} = .ordinary (.allocated 3600 400) ∧
    stockRights {rights1930 with acquisition := ⟨19370101,19370101⟩} = .outside :=
  by decide +kernel

theorem old_shares_and_missing_valuation :
    let n := {rights1930 with incomeWithinSixteenthAmendment := some false}
    underlyingStock n = .ordinary 3600 ∧
    underlyingStock {n with original := ⟨19130101,19130228⟩} = .outside ∧
    underlyingStock {n with holder := .corporationChapter2} = .outside ∧
    stockRights {n with shareByRegulation := none} =
      .needs "Historical FTB allocation between shares and rights" := by decide +kernel

theorem timely_claim_or_full_inclusion :
    let c := {rights1930 with holder := .corporationChapter3}
    stockRights {rights1930 with history := .sold 19400101 true (some 19410718)} =
      .ordinary (.taxableAtMarket 4000 800) ∧
    stockRights {rights1930 with history := .sold 19400101 true (some 19410719)} =
      .special (.noExclusion 4000 (some 4000)) ∧
    stockRights {c with history := .sold 19400101 true (some 19430506)} =
      .ordinary (.taxableAtMarket 4000 800) ∧
    stockRights {c with history := .sold 19400101 true (some 19430507)} =
      .special (.noExclusion 4000 none) := by decide +kernel

/-- §17688(D). Noncash assets distributed to the individual on the
acquisition day. Supply the liquidating corporation's *acquisition day* for
each block of shares or securities. Other assets have no such day. -/
inductive LiquidationAsset
  | stockOrSecurities (acquiredByCorporation value : Nat)
  | other (value : Nat)
  deriving Repr, ToJson, FromJson

def LiquidationAsset.value : LiquidationAsset → Nat
  | .stockOrSecurities _ v | .other v => v

def LiquidationAsset.recent : LiquidationAsset → Nat
  | .stockOrSecurities day v => if day > 19500815 then v else 0
  | .other _ => 0

def LiquidationAsset.validAt (day : Nat) : LiquidationAsset → Bool
  | .stockOrSecurities d _ => (readDate d).valid && d ≤ day
  | .other _ => true

structure Liquidation where
  acquisition : Acquisition
  taxableYearEnd : Nat
  adopted : Nat
  firstTransfer : Nat
  lastTransfer : Nat
  allStockCancelledOrRedeemed : Bool
  allPropertyTransferred : Bool
  sharesHeldAtAdoption : Bool
  writtenElectionFiled : Option Nat
  filingConformedToFTB : Bool
  noncorporateVotesAtAdoption : Nat
  noncorporateVotesWithValidWrittenElections : Nat
  cancelledSharesBasis : Nat
  cash : Nat
  assets : List LiquidationAsset
  /-- Ratable post-February 1913 E&P at month end, without reduction for
  that month's distributions and including accruals through completion. -/
  ratableEarnings : Nat
  deriving Repr, ToJson, FromJson

def liquidationGains (realized earnings cashAndRecentSecurities : Nat) : Nat × Nat :=
  let dividend := min realized earnings
  let further := min (realized - dividend) (cashAndRecentSecurities - earnings)
  (dividend, further)

theorem liquidation_ceiling (g earnings cashAndRecent : Nat) :
    let parts := liquidationGains g earnings cashAndRecent
    parts.1 + parts.2 = min g (max earnings cashAndRecent) := by
  dsimp [liquidationGains]
  omega

theorem liquidation_cash_recovered (prior cash assets recent earnings : Nat) :
    let parts := liquidationGains (cash + assets - prior) earnings (cash + recent)
    let basis := prior + parts.1 + parts.2 - cash
    basis + cash = prior + parts.1 + parts.2 := by
  have bound := liquidation_ceiling (cash + assets - prior) earnings (cash + recent)
  dsimp only at *
  omega

/-- The 1952 and 1954 amendments expanded the eligible calendar years
of transfer, effective by the shareholder's *taxable year end*. -/
def latestTransferYear (yearEnd : Nat) :=
  if yearEnd ≤ 19511231 then 1951 else if yearEnd ≤ 19521231 then 1952 else 1953

/-- §17758. Aggregate noncash basis. The original effective date of §17688
was September 22, 1951. If a later filing depends on the effective date of
an amendment or deadline relief, leave that determination open. -/
def liquidationBasis (x : Liquidation) : Outcome Nat :=
  let p := x.acquisition
  let proceeds := x.cash + (x.assets.map LiquidationAsset.value).sum
  let cap := x.cash + (x.assets.map LiquidationAsset.recent).sum
  let realized := proceeds - x.cancelledSharesBasis
  let parts := liquidationGains realized x.ratableEarnings cap
  let transferYear := x.firstTransfer / 10000
  if !p.valid || ![x.taxableYearEnd, x.adopted, x.firstTransfer, x.lastTransfer].all
      (fun d => (readDate d).valid) || x.taxableYearEnd < p.date ||
      x.taxableYearEnd ≥ p.yearStart + 10000 || x.adopted > x.firstTransfer ||
      p.date < x.firstTransfer || p.date > x.lastTransfer ||
      !x.assets.all (LiquidationAsset.validAt p.date) then
    .needs "Check tax year, plan, liquidation and property dates"
  else if x.adopted ≤ 19501231 || transferYear > latestTransferYear x.taxableYearEnd ||
      x.firstTransfer / 100 != x.lastTransfer / 100 || !x.allStockCancelledOrRedeemed ||
      !x.allPropertyTransferred || !x.sharesHeldAtAdoption || x.assets.isEmpty ||
      realized == 0 || !x.filingConformedToFTB then .outside
  else if x.noncorporateVotesAtAdoption == 0 ||
      x.noncorporateVotesWithValidWrittenElections > x.noncorporateVotesAtAdoption then
    .needs "Verify voting power eligible to vote on the plan, excluding corporate holdings"
  else if 5 * x.noncorporateVotesWithValidWrittenElections < 4 * x.noncorporateVotesAtAdoption then
    .outside
  else match x.writtenElectionFiled with
    | none => .outside
    | some filed =>
      let anniversary := ISO.afterMonths (readDate x.adopted) 1
      if !(readDate filed).valid || filed < max x.adopted 19510922 || !anniversary.valid then
        .needs "Verify written election and one-month anniversary"
      else if filed > max anniversary.stamp 19511022 then
        .needs "Check amendment effective-date filing period or other deadline relief"
      else carry p (.personal 17758) (x.cancelledSharesBasis + parts.1 + parts.2 - x.cash)

def liquidation1953 : Liquidation :=
  { acquisition := ⟨19530101,19530401⟩, taxableYearEnd := 19531231
    adopted := 19530210, firstTransfer := 19530401, lastTransfer := 19530430
    allStockCancelledOrRedeemed := true, allPropertyTransferred := true
    sharesHeldAtAdoption := true, writtenElectionFiled := some 19530310
    filingConformedToFTB := true, noncorporateVotesAtAdoption := 100
    noncorporateVotesWithValidWrittenElections := 80, cancelledSharesBasis := 5000
    cash := 1000, assets := [.stockOrSecurities 19500816 10000], ratableEarnings := 2000 }

theorem liquidation_dates_and_votes :
    liquidationBasis liquidation1953 = .ordinary 10000 ∧
    liquidationBasis {liquidation1953 with assets := [.stockOrSecurities 19500815 10000]} =
      .ordinary 6000 ∧
    liquidationBasis {liquidation1953 with noncorporateVotesWithValidWrittenElections := 79} =
      .outside ∧
    liquidationBasis {liquidation1953 with lastTransfer := 19530501} = .outside ∧
    liquidationBasis {liquidation1953 with
      acquisition := ⟨19540101,19540401⟩, taxableYearEnd := 19541231
      firstTransfer := 19540401, lastTransfer := 19540430} = .outside :=
  by decide +kernel

#print axioms personal_entry
#print axioms company_entry
#print axioms corporate_right_entry
#print axioms allocate_exchange
#print axioms reconcile_controlled
#print axioms no_debt_gain
#print axioms issuer_excluded_from_exchange
#print axioms both_sides
#print axioms land_for_shares_and_cash
#print axioms control_boundaries
#print axioms debt_and_noncash
#print axioms alternate_exchanges
#print axioms utility_exceptions
#print axioms transition_dates
#print axioms full_transferor_adjustment
#print axioms distributed_boot
#print axioms corporate_merger
#print axioms retained_control_and_party_stock
#print axioms reorganization_eligibility
#print axioms capital_receipt_cut
#print axioms exact_allocation
#print axioms partnership_inside_and_outside
#print axioms spin_distribution
#print axioms strict_claim_deadline
#print axioms early_taxable_right
#print axioms taxable_rights_differ_by_holder
#print axioms old_shares_and_missing_valuation
#print axioms timely_claim_or_full_inclusion
#print axioms liquidation_ceiling
#print axioms liquidation_cash_recovered
#print axioms liquidation_dates_and_votes

end TaxLaw.HistoricalBasis
