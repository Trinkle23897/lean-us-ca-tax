import TaxLaw.TransferAssessments

namespace TaxLaw.Succession
open Lean
deriving instance Repr, ToJson, FromJson for BeforeDeath
end TaxLaw.Succession

namespace TaxLaw.IncomeDeductionsLaw
open Succession CodeConstructionLaw Lean
open California (Date)

/-- Amounts and qualifying consideration are dollars. The two gross
    computations for §6166 each carry a business and an adjusted gross. -/
structure PriorInterest where
  transfer : BeforeDeath
  movedFromGrantorPortion676Without672e : Bool
  closelyHeldBeforeAndAfter : Option ((Nat × Nat) × (Nat × Nat))
  deriving Repr, ToJson, FromJson
def installmentShare (x : Nat × Nat) :=
  x.2 > 0 && 100*x.1 > 35*x.2
def qualifiesBothShares (x : PriorInterest) :=
  x.closelyHeldBeforeAndAfter.map (fun z => installmentShare z.1 && installmentShare z.2)
def priorInterestRows (x : PriorInterest) : List EstimateLine :=
  let r := x.transfer
  let (ordinary,tax,special) := priorTransfer r
  let relevant := [2036,2037,2038,2042].contains r.codeIfPowerKept
  let specialOnly := taxUnless r.withinThree (r.fullSale || !r.specialPurposeLifePolicyOrReportableGift)
  [baseLine true (ordinary+tax),
   taxLine r.withinThree "Transfer or relinquishment within three years.",
   numbers relevant r.codeIfPowerKept,baseLine true ordinary,baseLine r.withinThree tax,
   baseLine true special,specialOnly "Use the expanded gross amount for §303(b).",
   specialOnly "Use the expanded gross amount for §2032A.",
   specialOnly "Use the expanded gross amount for the Chapter 64 lien.",
   baseLine true special,
   taxLine (qualifiesBothShares x == some true) "More than 35% both with and without §2035(a)." ++
     taxLine (qualifiesBothShares x == some false) "Fails the dual §6166 test.",
   taxLine (!r.specialPurposeLifePolicyOrReportableGift) "Disregard the non-policy, nonreportable transfer for §2035(c)(1).",
   taxLine r.fullSale "Exclude from (a) and (c)(1).",
   taxLine x.movedFromGrantorPortion676Without672e "Treat as transferred directly for §§2035 and 2038."]

structure RetainedInterest where
  transfer : Retention
  couldEnjoyOrReceiveIncome : Bool
  couldDesignateEnjoyment : Bool
  jointResolutionMarch1931Applies : Bool
  earlyReversionExpress : Bool
  reversionMayReturn : Bool
  reversionThroughDisposition : Bool
  onlyTerminationPower : Bool
  noticeOrDelayedEffect : Bool
  valueExcludedByWaitingPeriod : Nat
  deriving Repr, ToJson, FromJson

def checkedRetention (x : RetainedInterest) :=
  let r := x.transfer
  r.date.valid && r.voteOrAttributedPeakLastThreeAfterTransferBP ≤ 10000 &&
    (x.couldEnjoyOrReceiveIncome || x.couldDesignateEnjoyment) == r.enjoymentIncomeOrPowerToDesignate &&
    (r.reversionOtherThanIncome == 0 || x.reversionMayReturn || x.reversionThroughDisposition) &&
    !(r.heldAtDeath && r.releasedWithinThree) &&
    (x.noticeOrDelayedEffect || x.valueExcludedByWaitingPeriod == 0) &&
    x.valueExcludedByWaitingPeriod ≤ r.fmv
def coversEnjoyment (x : RetainedInterest) :=
  let stamp := x.transfer.date.stamp
  19310304 ≤ stamp && (19320607 ≤ stamp || x.jointResolutionMarch1931Applies)
def coversReversion (x : RetainedInterest) :=
  let stamp := x.transfer.date.stamp
  19160907 < stamp && (19491008 ≤ stamp || x.earlyReversionExpress)
def coversChanges (x : RetainedInterest) :=
  x.transfer.alterRevokeAmendOrTerminate && (19360622 < x.transfer.date.stamp || !x.onlyTerminationPower)

/-- One economic interest can satisfy several tests. Where their coverage
    only partly overlaps, split the asset into disjoint interests first. -/
def retentionAmounts (x : RetainedInterest) :=
  let r := x.transfer
  let here := r.heldAtDeath || r.releasedWithinThree
  let enjoyed := remaining r (here && coversEnjoyment x && retained r)
  let returned := remaining r (here && coversReversion x && reverts r)
  let changed := remaining r (here && coversChanges x) - x.valueExcludedByWaitingPeriod
  (enjoyed,returned,changed)
def oneRetained (x : RetainedInterest) :=
  let (u,v,w) := retentionAmounts x
  max u (max v w)
theorem retained_interest_cap (x : RetainedInterest) :
    oneRetained x ≤ x.transfer.fmv-x.transfer.qualifyingPrice ∧
    (x.transfer.fullAdequateBonaFideSale = true → oneRetained x = 0) := by
  simp only [oneRetained,retentionAmounts,remaining,subtractPrice]
  grind

def lifePowerRows (x : RetainedInterest) : List EstimateLine :=
  let r := x.transfer
  let ok := checkedRetention x && coversEnjoyment x
  let vote := r.retainedVote && r.voteOrAttributedPeakLastThreeAfterTransferBP ≥ 2000
  let included := (retentionAmounts x).1
  [baseLine ok (if r.heldAtDeath then included else 0) ++
     missingEstimate (!checkedRetention x) "Reconcile date, rights and value.",
   taxLine (ok && x.couldEnjoyOrReceiveIncome) "Enjoyment or income right.",
   taxLine (ok && x.couldDesignateEnjoyment) "Right to designate possession or enjoyment.",
   taxLine (ok && vote) "Retained vote counts as enjoyment.",
   numbers (ok && vote) r.voteOrAttributedPeakLastThreeAfterTransferBP,
   baseLine (ok && vote && r.releasedWithinThree) included,
   taxLine (!coversEnjoyment x) "Transfer excluded by the early-date rule."]
def reversionRows (x : RetainedInterest) : List EstimateLine :=
  let r := x.transfer
  let ok := checkedRetention x && coversReversion x
  [baseLine ok (if r.heldAtDeath then (retentionAmounts x).2.1 else 0),
   taxLine (ok && r.survivesOnly) "Requires survival to obtain possession or enjoyment.",
   taxLine (ok && 20*r.reversionOtherThanIncome > r.fmv) "Reversion exceeds 5%.",
   baseLine ok r.reversionOtherThanIncome,
   taxLine (ok && x.reversionMayReturn) "Possible return to decedent or estate.",
   taxLine (ok && x.reversionThroughDisposition) "Value the power of disposition as a possible return.",
   taxLine (ok && r.otherGeneralPowerImmediatelyUsable) "Immediately exercisable general power excludes this interest."]
def changePowerRows (x : RetainedInterest) : List EstimateLine :=
  let r := x.transfer
  let valid := checkedRetention x
  let newer := 19360622 < r.date.stamp
  let n := (retentionAmounts x).2.2
  [baseLine valid n,baseLine (valid && newer) n,baseLine (valid && !newer) n,
   baseLine (valid && x.noticeOrDelayedEffect) x.valueExcludedByWaitingPeriod ++
     taxLine (x.noticeOrDelayedEffect && r.heldAtDeath) "Count the power at death subject to the excluded-interest adjustment."]

def voteInterest (votingBP : Nat) : RetainedInterest :=
  let r : Retention := ⟨⟨2020,1,15⟩,false,3000000,400000,true,false,true,votingBP,true,150000,false,false,true,false⟩
  ⟨r,false,false,false,false,true,false,false,false,0⟩
def bothRights : RetainedInterest :=
  let i := voteInterest 2000
  {i with transfer := {i.transfer with reversionOtherThanIncome := 150001, alterRevokeAmendOrTerminate := true}}
def beforePower : PriorInterest :=
  ⟨⟨true,2036,false,2600000,220000,3000000,true⟩,true,some ((3600000,10000000),(3600000,12600000))⟩
theorem three_tests_one_interest :
    oneRetained (voteInterest 1999) = 0 ∧ oneRetained (voteInterest 2000) = 2600000 ∧
    retentionAmounts bothRights = (2600000,2600000,2600000) ∧ oneRetained bothRights = 2600000 ∧
    qualifiesBothShares beforePower = some false ∧
    oneRetained {bothRights with transfer := {bothRights.transfer with fullAdequateBonaFideSale := true}} = 0 := by
  decide +kernel
end TaxLaw.IncomeDeductionsLaw
