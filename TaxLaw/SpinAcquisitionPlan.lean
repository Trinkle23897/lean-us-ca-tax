import TaxLaw.SpinPurchaseHistory

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)

inductive Acquisition355 where
  | ordinary | distributorAcquiresControlled | onDistributorStockOrSecurities
  | onPredecessorStockOrSecurities | noExistingPercentageFalls | successorAcquiresAssets
  deriving Repr, FromJson, ToJson, DecidableEq
structure OwnershipChange where
  date : Date
  power : JointPower
  form : Acquisition355 := .ordinary
  alreadyHeldUnderPlan : Bool := false
  regulatoryOverride : Option Bool := none
  linked : Option Bool
  -- Only enter a regulatory suspension after establishing its effect
  -- on the particular acquisition's four-year presumption.
  regulatoryTimingOverride : Option Bool := none
  deriving Repr, FromJson, ToJson
def eligibleAcquisition355 (s : OwnershipChange) :=
  s.regulatoryOverride.getD
    (s.form == .ordinary || s.form == .successorAcquiresAssets || s.alreadyHeldUnderPlan)
def presumedTiming (day : Date) (s : OwnershipChange) :=
  s.regulatoryTimingOverride.getD
    ((anniversaryBefore day 2).stamp ≤ s.date.stamp && s.date.stamp < (ISO.afterMonths day 24).stamp)
def confirmedLink (s : OwnershipChange) := eligibleAcquisition355 s && s.linked == some true
def presumedLink (day : Date) (s : OwnershipChange) :=
  eligibleAcquisition355 s && presumedTiming day s && s.linked != some false

-- A schedule per issuer, incorporating the applicable predecessor
-- and successor rules. The interests aggregate across all acquirers
-- on a consistent, nonduplicated vote and value denominator.
structure Acquisitions355 where
  acquisitions : List OwnershipChange
  deriving Repr, FromJson, ToJson
def aggregatedShift (condition : OwnershipChange → Bool) (s : Acquisitions355) :=
  combinedSize ((s.acquisitions.filter condition).map (·.power))
structure ShiftAnalysis where
  distributed : Date
  purchasers : List StockCluster := []
  purposeExceptionByRegulation : Bool := false
  byIssuer : List Acquisitions355
  allTogetherAfterPlan : Bool := false
  inTitle11OrSimilarCase : Bool := false
  stockDistributionWithin1504a : Bool := false
  regulatoryReliefFrom355f : Bool := false
  issuerGainLimitUnderRegulation : Option Nat := none
  secretaryNotified : Option Date := none
  planRelatedPersonsAttributionAndTimingConfirmed : Bool
  deriving Repr, FromJson, ToJson
def validShift (x : ShiftAnalysis) :=
  let d := x.distributed
  x.planRelatedPersonsAttributionAndTimingConfirmed && d.valid && (anniversaryBefore d 5).valid &&
    (anniversaryBefore d 2).valid && (ISO.afterMonths d 24).valid &&
    x.purchasers.all (validCluster d) &&
    x.byIssuer.all (fun t => t.acquisitions.all (fun s => s.date.valid && powerSize s.power ≤ 10000) &&
      aggregatedShift confirmedLink t ≤ 10000 && aggregatedShift (presumedLink d) t ≤ 10000)
def shiftSize (x : ShiftAnalysis) (test : OwnershipChange → Bool) :=
  (x.byIssuer.map (aggregatedShift test)).foldl max 0
def acquired355d (x : ShiftAnalysis) :=
  if x.purposeExceptionByRegulation then 0 else highestBadOwnership x.distributed x.purchasers
def changeAfterPlan (x : ShiftAnalysis) : Reorg.Change :=
  ⟨acquired355d x,shiftSize x confirmedLink,shiftSize x (presumedLink x.distributed),
    false,x.allTogetherAfterPlan || x.inTitle11OrSimilarCase⟩
def affectedD (x : ShiftAnalysis) : Bool := acquired355d x ≥ 5000
def affectedE (x : ShiftAnalysis) := !affectedD x && Reorg.notQualifiedProperty (changeAfterPlan x)
def barredF (x : ShiftAnalysis) :=
  x.stockDistributionWithin1504a && !x.regulatoryReliefFrom355f && affectedE x
def notificationLimit (x : ShiftAnalysis) : Option Date := do
  let notice ← x.secretaryNotified
  let last := ISO.afterMonths notice 36
  guard (notice.valid && x.distributed.stamp ≤ notice.stamp && last.valid)
  return last
theorem earlier_purchase_priority (x : ShiftAnalysis) (h : affectedD x) : ¬affectedE x := by
  simp [affectedE,h]

def onePresumed (d : Date) (bp : Nat) : OwnershipChange := {date := d,power := ⟨bp,0⟩,linked := none}
def timedShift (d : Date) (bp : Nat) : ShiftAnalysis :=
  {distributed := spinDay,byIssuer := [⟨[onePresumed d bp]⟩],planRelatedPersonsAttributionAndTimingConfirmed := true}
theorem four_year_presumption :
    affectedE (timedShift ⟨2023,6,1⟩ 5000) ∧ ¬affectedE (timedShift ⟨2023,5,31⟩ 5000) ∧
    affectedE (timedShift ⟨2027,5,31⟩ 5000) ∧ ¬affectedE (timedShift ⟨2027,6,1⟩ 5000) ∧
    ¬affectedE {timedShift spinDay 5000 with inTitle11OrSimilarCase := true} := by decide +kernel
theorem acquisition_exception_reversed :
    let s := {onePresumed spinDay 5000 with form := .onDistributorStockOrSecurities}
    ¬presumedLink spinDay s ∧ presumedLink spinDay {s with alreadyHeldUnderPlan := true} ∧
    ¬presumedLink spinDay {s with alreadyHeldUnderPlan := true,linked := some false} :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
