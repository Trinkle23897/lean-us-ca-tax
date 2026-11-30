import TaxLaw.CorporateSharePaths
import TaxLaw.StockHistoryForLosses

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)

-- The two ten-year lookbacks cover different transfers. For an entity
-- the extension to related persons applies to dispositions under (B)(ii).
inductive PriorStock302 where
  | receivedRedeemedShares (fromAttributedHolder : Bool)
  | conveyedShares (toCurrentAttributedHolder allRedeemedTogether : Bool)
  deriving Repr, FromJson, ToJson
structure PriorTransfer302 where
  on : Date
  kind : PriorStock302
  principalAvoidanceUS : Bool
  principalAvoidanceState : Bool
  deriving Repr, FromJson, ToJson
def conflicts302 (distributee : Bool) (d : Date) (e : PriorTransfer302) :=
  (firstOfEndingYears d 10).stamp ≤ e.on.stamp && e.on.stamp ≤ d.stamp &&
  match e.kind with
  | .receivedRedeemedShares attributed => distributee && attributed
  | .conveyedShares attributed simultaneous => attributed && !simultaneous

-- Reg. §1.302-4 extends the check to the relevant parents,
-- subsidiaries and successors. A creditor's claim must be genuinely
-- nonproprietary and unsubordinated.
inductive Interest302 where
  | shares | managementOrEmployment | proprietaryOrOther | inheritedStock
  | mereCreditor | creditorEnforcementOtherThanStock
  deriving Repr, FromJson, ToJson, DecidableEq
structure Acquisition302 where
  on : Date
  interest : Interest302
  properNoticeUS : Option Date := none
  properNoticeState : Option Date := none
  deriving Repr, FromJson, ToJson
def disqualifies302 (d : Date) (a : Acquisition302) :=
  d.stamp ≤ a.on.stamp && a.on.stamp < (ISO.afterMonths d 120).stamp &&
    ![Interest302.inheritedStock,.mereCreditor,.creditorEnforcementOtherThanStock].contains a.interest
def oneYearFromNotice (state : Bool) (a : Acquisition302) : Option Date := do
  let n ← if state then a.properNoticeState else a.properNoticeUS
  let last := ISO.afterMonths n 12
  guard (n.valid && n.stamp ≥ a.on.stamp && last.valid)
  return last
def validReentry (d asOf : Date) (a : Acquisition302) :=
  a.on.valid && d.stamp ≤ a.on.stamp && a.on.stamp ≤ asOf.stamp &&
    [a.properNoticeUS,a.properNoticeState].all (fun n =>
      n.all (fun t => t.valid && a.on.stamp ≤ t.stamp && t.stamp ≤ asOf.stamp))
structure AgreementParty where
  noImmediateInterestExceptCreditor : Bool := true
  statementWithFirstReturnAndRecords : Bool := false
  jointAndSeveral : Bool := false
  transfers : List PriorTransfer302 := []
  reentries : List Acquisition302 := []
  deriving Repr, FromJson, ToJson
structure NoticeHistory where
  asOf : Date
  distributee : AgreementParty
  relatedUnder318a1Then3 : List AgreementParty
  coveredInterestsPersonsAndNoticeFactsEstablished : Bool
  deriving Repr, FromJson, ToJson
def waiverParties (a : NoticeHistory) := a.distributee :: a.relatedUnder318a1Then3
def history302Valid (entity : Bool) (d : Date) (a : NoticeHistory) :=
  a.coveredInterestsPersonsAndNoticeFactsEstablished && a.asOf.valid && d.stamp ≤ a.asOf.stamp &&
    (entity || a.relatedUnder318a1Then3.isEmpty) &&
    (waiverParties a).all (fun p =>
      p.transfers.all (fun t => t.on.valid && t.on.stamp ≤ d.stamp) &&
      p.reentries.all (validReentry d a.asOf))
def restrictedTransfers (d : Date) (a : NoticeHistory) :=
  a.distributee.transfers.filter (conflicts302 true d) ++
    a.relatedUnder318a1Then3.flatMap (fun p => p.transfers.filter (conflicts302 false d))
def regainedInterests (d : Date) (a : NoticeHistory) :=
  ((waiverParties a).flatMap (·.reentries)).filter (disqualifies302 d)
def conditions302 (stateCorporateTax : Bool) (d : Date) (a : NoticeHistory) : Payout.Waiver :=
  let people := waiverParties a
  let prior := restrictedTransfers d a
  let barred := prior.any (fun t => if stateCorporateTax then t.principalAvoidanceState
                                     else t.principalAvoidanceUS)
  ⟨people.all (·.noImmediateInterestExceptCreditor),people.all (·.statementWithFirstReturnAndRecords),
   !prior.isEmpty,!barred,!(regainedInterests d a).isEmpty,a.relatedUnder318a1Then3.all (·.jointAndSeveral)⟩

structure QualifiedBusiness302 where
  activelyAndContinuouslySince : Date
  taxableAcquisition : Option Date
  deriving Repr, FromJson, ToJson
def validBusiness302 (d : Date) (p : QualifiedBusiness302) :=
  p.activelyAndContinuouslySince.valid && p.activelyAndContinuouslySince.stamp ≤ d.stamp &&
  p.taxableAcquisition.all (fun t => t.valid && t.stamp ≤ d.stamp)
def qualifiedActivity302 (d : Date) (p : QualifiedBusiness302) :=
  let start := firstOfEndingYears d 5
  validBusiness302 d p && p.activelyAndContinuouslySince.stamp ≤ start.stamp &&
    !p.taxableAcquisition.any (fun t => t.stamp ≥ start.stamp)
structure PartialWindUp where
  pursuantToPlanAdopted : Date
  startOfPriorTaxableYear : Date
  corporateDividendDissimilarityIndependentlyProved : Bool
  businessCeasedOrDistributed : Option QualifiedBusiness302
  activeImmediatelyAfter : Option QualifiedBusiness302
  proRata : Bool
  deriving Repr, FromJson, ToJson
def qualifiedWindUp (d : Date) (w : PartialWindUp) :=
  w.businessCeasedOrDistributed.any (qualifiedActivity302 d) &&
    w.activeImmediatelyAfter.any (qualifiedActivity302 d)
def contractionInTime (d : Date) (w : PartialWindUp) :=
  w.startOfPriorTaxableYear.stamp ≤ w.pursuantToPlanAdopted.stamp &&
    w.pursuantToPlanAdopted.stamp ≤ d.stamp
def validWindUp (d : Date) (w : PartialWindUp) :=
  w.startOfPriorTaxableYear.valid && w.pursuantToPlanAdopted.valid &&
  w.startOfPriorTaxableYear.stamp ≤ d.stamp &&
    w.businessCeasedOrDistributed.all (validBusiness302 d) &&
    w.activeImmediatelyAfter.all (validBusiness302 d)
theorem pro_rata_does_not_bar_contraction (d : Date) (w : PartialWindUp) (b : Bool) :
    qualifiedWindUp d {w with proRata := b} = qualifiedWindUp d w := rfl
def familyExitDate : Date := ⟨2025,7,1⟩
theorem ten_year_interests :
    disqualifies302 familyExitDate {on := ⟨2035,6,30⟩, interest := .managementOrEmployment} ∧
    !disqualifies302 familyExitDate {on := ⟨2035,7,1⟩, interest := .shares} ∧
    !disqualifies302 familyExitDate {on := ⟨2026,8,1⟩, interest := .inheritedStock} ∧
    !conflicts302 true familyExitDate ⟨⟨2025,4,30⟩,.conveyedShares true true,true,true⟩ := by decide +kernel
end TaxLaw.CorporateEarningsLaw
