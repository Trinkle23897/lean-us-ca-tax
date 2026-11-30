import TaxLaw.FederalIndividualRate
import TaxLaw.DeferredToNewShares

namespace TaxLaw.IncomeDeductionsLaw
open Lean StockExclusionLaw

structure StockLink where
  onDay : Date
  event : Event
  atDeath : Bool
  deriving Repr, ToJson, FromJson

/-- No status, status without a transfer limit, or status subject to
    the first nonqualifying issuer's built-in gain limit (§1202(h)(4)).
    Later exchanges take their carried limit solely from the chain. -/
def stepTransfer (prior : Option Nat) (e : Event) : Option (Option Nat) :=
  let next := match e with
    | .replacement b r => .replacement b {r with previousFirstTransferCap := prior}
    | e => e
  match retain next with
  | .noSpecialTreatment => none
  | .oldDate v => some (prior.orElse fun _ => v)
  | .sameStockPeriod | .sameMannerAndContinuousPeriod => some prior

def followTransfers (initial : Option Nat) : List StockLink → Option (Option Nat)
  | [] => some initial
  | h::rest => (stepTransfer initial h.event).bind (fun next => followTransfers next rest)

theorem continuing_ceiling (links : List StockLink) (limit : Nat) :
    followTransfers (some limit) links = none ∨ followTransfers (some limit) links = some (some limit) := by
  induction links with
  | nil => exact .inr rfl
  | cons h t ih =>
    have keep : stepTransfer (some limit) h.event = none ∨
        stepTransfer (some limit) h.event = some (some limit) := by
      simp only [stepTransfer]
      generalize retain _ = state
      cases state <;> simp
    rcases keep with rejected | accepted
    · exact .inl (by simp [followTransfers,rejected])
    · simpa [followTransfers,accepted] using ih

/-- Nonoverlapping one-lot claim. Recognized gain and the basis
    ignoring additions are before the special §1202(i) floors.
    A true confirmation includes complete transfer and redemption
    histories, all contribution basis uplifts still outstanding,
    §7703, §1223, §304, §1244 and absence of competing limits.
    For a valid hedge election report gain at the first-day FMV.
    A further disposition requires a separate basis reconciliation. -/
structure OneShareHistory where
  original : QSBS.Stock
  holderNotCorporation : Bool
  filing : TaxCode.Individual.Filing
  yearStart : Date
  firstHolding : Date
  history : List StockLink
  handoff : Option Assets.Pass
  hedge : Option Offset
  issuePropertyMarketValue : Option Nat
  postIssueProperty : List (Nat × Nat)
  eligibleZoneThrough2018AfterCap : Nat
  dcEnterprise : Bool
  yearIncrease15m : Option Nat
  earlierNewThresholdExceeded : Bool
  chronologyBasisAndOtherFindingsComplete : Bool
  deriving Repr, ToJson, FromJson

def validLink (s : QSBS.Stock) (link : StockLink) : Bool :=
  link.onDay.valid && s.issued.stamp ≤ link.onDay.stamp && link.onDay.stamp ≤ s.sold.stamp &&
  match link.event with
  | .giftOrDeath => true
  | .replacement b r => !link.atDeath && b && r.previousFirstTransferCap.isNone
  | _ => !link.atDeath

def coverageInterval (q : OneShareHistory) : Interval :=
  ⟨q.firstHolding,q.original.sold,q.yearStart,q.holderNotCorporation,false⟩

def basisPremium (x : Nat × Nat) := Norms.capitalFloor x.1 x.2 - x.1
def specialAtIssue (q : OneShareHistory) :=
  q.issuePropertyMarketValue.getD q.original.issueBasisForLimit - q.original.issueBasisForLimit
def subsequentPremium (q : OneShareHistory) := (q.postIssueProperty.map basisPremium).sum
def gainForExclusion (q : OneShareHistory) :=
  q.original.gain - specialAtIssue q - subsequentPremium q
def basisForLimit (q : OneShareHistory) :=
  q.handoff.map Assets.Pass.proportionateBasis |>.getD (q.original.issueBasisForLimit + specialAtIssue q)

def consistentHistory (q : OneShareHistory) : Bool :=
  let s := q.original
  q.chronologyBasisAndOtherFindingsComplete && intervalOK (coverageInterval q) &&
  s.issued.valid && s.issued.stamp ≤ s.sold.stamp &&
  (s.acquisition == .nonStockProperty) == q.issuePropertyMarketValue.isSome &&
  (s.acquisition != .nonStockProperty || s.issued.stamp == q.firstHolding.stamp) &&
  q.handoff.all (fun p => p.attributableGrossGain == s.gain && q.issuePropertyMarketValue.isNone &&
      q.postIssueProperty.isEmpty && p.proportionateBasis ≤ s.issueBasisForLimit) &&
  q.history.all (validLink s) && decide (q.history.Pairwise (fun a b => a.onDay.stamp ≤ b.onDay.stamp)) &&
  q.hedge.any facesBar == s.offsettingShortPosition &&
  q.hedge.all (fun p => !facesBar p || (p.firstHedge.firstBy1223.stamp == q.firstHolding.stamp &&
     p.firstHedge.qualifiedNonCorporatePortion == q.holderNotCorporation &&
     p.firstHedge.disposed.stamp ≤ s.sold.stamp && s.issued.stamp ≤ p.firstHedge.disposed.stamp)) &&
  (!newYears true (coverageInterval q) || q.yearStart.year ≤ 2026 || q.yearIncrease15m.isSome)

def capYear (q : OneShareHistory) : Assets.IssuerLimits :=
  ⟨q.yearStart.stamp,q.filing == .mfs,q.original.priorUsed,0,q.earlierNewThresholdExceeded,
     q.yearIncrease15m.getD 0,basisForLimit q⟩

structure ExclusionLedger where
  meetsStockTests : Bool
  shortBarLifted : Bool
  deemedFMVSale : Bool
  annualDollarLimit : Nat
  aggregateBasisLimit : Nat
  eligibleGain : Nat
  taken : Nat
  beginsNewPermanentZero : Bool
  ordinaryPercentage : Nat
  zoneAmount : Nat
  excluded : Nat
  gainAt28 : Nat
  otherGain : Nat
  amtPreference : Nat
  stateGain : Nat
  deriving DecidableEq, Repr, ToJson

def exclusionLedger (q : OneShareHistory) : Option ExclusionLedger := do
  guard (consistentHistory q)
  let s := q.original
  let oldStock ← StockExclusionLaw.qualified true s
  let (allowed,deemed) ← match q.hedge with
    | none => some (true,false)
    | some h => position true h
  guard (!deemed || q.hedge.any (fun h => h.firstHedge.disposed.stamp == s.sold.stamp))
  let time := coverageInterval q
  let pct ← percentage true time
  let continuity := followTransfers none q.history
  let basis := gainForExclusion q
  let gross := min basis (continuity.join.getD basis)
  let passed := q.handoff.map (fun a => (Assets.passthrough a).map Prod.fst)
  let p := passed.getD (some gross)
  let eligible := if oldStock && allowed && continuity.isSome && pct > 0 then min gross (p.getD 0) else 0
  let modern := newYears true time
  let (d,b) := Assets.issuerTerms (capYear q) modern
  let taken := min eligible (max d b)
  let zone := if pct == 50 && !modern && q.firstHolding.stamp > 20001221 && !q.dcEnterprise &&
      s.empowermentZoneGain then q.eligibleZoneThrough2018AfterCap else 0
  guard (zone ≤ taken)
  let excluded := ((taken-zone)*pct+60*zone+50)/100
  let preference := if q.firstHolding.stamp ≤ 20100927 then (7*excluded+50)/100 else 0
  return ⟨oldStock,allowed,deemed,d,b,eligible,taken,modern && eligible > d,
          pct,zone,excluded,taken-excluded,s.gain-taken,preference,s.gain⟩

def exchangeInto (day : Date) (qualified : Bool) (builtIn : Nat) : StockLink :=
  ⟨day,.replacement true ⟨true,true,false,false,qualified,builtIn,none⟩,false⟩

def twiceExchanged (earlierQualifies : Bool) : OneShareHistory :=
  let s := {raised 2017 3 90000 950000 with priorUsed := 0, sold := ⟨2025,10,16⟩}
  let sequence := [exchangeInto ⟨2020,9,1⟩ earlierQualifies 270000,
                   exchangeInto ⟨2023,8,10⟩ false 500000]
  ⟨s,true,.single,⟨2025,1,1⟩,s.issued,sequence,none,none,none,[],0,false,none,false,true⟩

theorem first_binding_exchange :
    (exclusionLedger (twiceExchanged true)).map (fun r => (r.excluded,r.otherGain)) = some (500000,450000) ∧
    (exclusionLedger (twiceExchanged false)).map (fun r => (r.excluded,r.otherGain)) = some (270000,680000) :=
  by decide +kernel

end TaxLaw.IncomeDeductionsLaw
