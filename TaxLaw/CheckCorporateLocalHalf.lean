import TaxLaw.CheckCorporateRetailCharges
import TaxLaw.CheckCorporateRealignment
import TaxLaw.CheckCorporateSeparateDuties

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck
open California (Date)

inductive Court where
  | californiaSupreme | californiaAppeal | other
  deriving DecidableEq, Repr, ToJson, FromJson
inductive ClassificationUnderXVI8b where
  | generalFundProceedsAppropriatedUnderXIIIB | allocatedLocalProceeds | neither
  deriving DecidableEq, Repr, ToJson, FromJson

structure FundJudgment where
  court : Court
  finalAsToDeposited6051point2And6201point2Revenues : Bool
  classification : ClassificationUnderXVI8b
  financeNotifiedBoard : Option Date
  deriving Repr, ToJson, FromJson

def triggeringDecision (q : FundJudgment) :=
  q.finalAsToDeposited6051point2And6201point2Revenues &&
    q.court != .other && q.classification != .neither

def AdverseDecision (q : FundJudgment) :=
  (q.court = .californiaAppeal ∨ q.court = .californiaSupreme) ∧
   (q.classification = .generalFundProceedsAppropriatedUnderXIIIB ∨ q.classification = .allocatedLocalProceeds) ∧
   q.finalAsToDeposited6051point2And6201point2Revenues

theorem constitutional_ground (q : FundJudgment) :
    triggeringDecision q ↔ AdverseDecision q := by
  cases a : q.court <;> cases b : q.classification <;>
    simp [triggeringDecision,AdverseDecision,a,b]

inductive LocalQuestion where
  | levy (act : RetailAct)
  | revenue (saleDay : Date) (newlyReceivedCents : Nat) (financeFoundHistoricalExcess : Bool)
  | effectOfJudgment (decision : FundJudgment)
  deriving Repr, ToJson, FromJson

inductive HalfCent where
  | additional (tax : ComponentTax)
  | treasuryToLocalRevenueFund17600 (cents : Nat)
  | priorSatisfiedNoAdjustmentAndCurrentDeposit17600 (cents : Nat)
  | ceases (firstInoperativeDay : Date)
  deriving Repr, DecidableEq, ToJson

def prospectiveNotice (q : FundJudgment) : Outcome HalfCent :=
  if !triggeringDecision q then .outside
  else match q.financeNotifiedBoard with
    | none => .outside
    | some d => requireFacts (salesYear d) salesYearGap (.special (.ceases (SalesAct.nextQuarter d)))

def Ends (q : FundJudgment) (y : Outcome HalfCent) :=
  ((¬ AdverseDecision q ∨ q.financeNotifiedBoard = none) ∧ y = .outside) ∨
   (AdverseDecision q ∧ ∃ d, q.financeNotifiedBoard = some d ∧
      Supported (salesYear d) salesYearGap (y = .special (.ceases (SalesAct.nextQuarter d))) y)

theorem after_an_actual_notice (q : FundJudgment) (y : Outcome HalfCent) :
    prospectiveNotice q = y ↔ Ends q y := by
  simp only [Ends,←constitutional_ground]
  unfold prospectiveNotice
  cases triggeringDecision q <;> cases q.financeNotifiedBoard <;> simp [Supported,requireFacts] <;> grind

def processing1991Fund (d : Date) :=
  d.valid && 19910715 ≤ d.stamp && d.stamp < 20260101

def halfLevy (s : Bool) : LocalQuestion → Outcome HalfCent
  | .levy x => identified HalfCent.additional (chargeLayer s .realignment x)
  | .revenue d n excess => requireFacts (processing1991Fund d) allocationGap
      (if frozenPeriod d excess then .special (.priorSatisfiedNoAdjustmentAndCurrentDeposit17600 n)
       else .ordinary (.treasuryToLocalRevenueFund17600 n))
  | .effectOfJudgment q => prospectiveNotice q

def HalfLaw (s : Bool) (q : LocalQuestion) (y : Outcome HalfCent) : Prop :=
  match q with
  | .levy x => Assigned HalfCent.additional (LayerLaw s .realignment x) y
  | .revenue d n excess => Supported (processing1991Fund d) allocationGap
      ((AlreadyMet d excess ∧ y = .special (.priorSatisfiedNoAdjustmentAndCurrentDeposit17600 n)) ∨
       (¬AlreadyMet d excess ∧ y = .ordinary (.treasuryToLocalRevenueFund17600 n))) y
  | .effectOfJudgment j => Ends j y

theorem all_local_proceeds (s : Bool) (q : LocalQuestion) (y : Outcome HalfCent) :
    halfLevy s q = y ↔ HalfLaw s q y := by
  cases q with
  | levy x => exact assigned (privilege_or_consumption s .realignment x) _ y
  | effectOfJudgment j => exact after_an_actual_notice j y
  | revenue d n excess =>
    apply supported Iff.rfl
    simp only [←all_credits_stand]
    cases frozenPeriod d excess <;> simp [eq_comm]

def collected (s : Bool) := rule (HalfLaw s) (halfLevy s) (all_local_proceeds s)
    (.levy (if s then bookCharge else bookUsed))

def localSaleRule := collected true
def localUseRule := collected false

theorem notice_rolls_to_next_quarter :
    prospectiveNotice ⟨.californiaAppeal,true,.allocatedLocalProceeds,some ⟨2025,10,1⟩⟩ =
      .special (.ceases ⟨2026,1,1⟩) ∧
    prospectiveNotice ⟨.californiaSupreme,true,.allocatedLocalProceeds,none⟩ = .outside ∧
    prospectiveNotice ⟨.other,true,.allocatedLocalProceeds,some ⟨2025,3,1⟩⟩ = .outside := by
  decide +kernel

theorem new_receipts_do_not_reopen_prior_credits :
    halfLevy true (.revenue ⟨2015,7,1⟩ 45000 true) =
      .special (.priorSatisfiedNoAdjustmentAndCurrentDeposit17600 45000) ∧
    halfLevy false (.revenue ⟨2016,7,1⟩ 45000 true) =
      .ordinary (.treasuryToLocalRevenueFund17600 45000) := by decide +kernel

end TaxLaw.CheckCorporate
