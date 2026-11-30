import TaxLaw.ItemsFollowingAcquisition

namespace TaxLaw.CorporateEarningsLaw
open Lean
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

-- Only the single acquirer's 2025 return. The predecessor's tax
-- through transfer and the holders' exchange tax belong to separate
-- returns. Amounts have survived expiry and independent restrictions.
structure AcquiredLoss where
  deal : SuccessionFacts
  acquirer : Corp.Corporation2025
  lossYear : Nat
  federalAvailable : Nat
  californiaAvailable : Nat
  stateAMTAvailable : Nat
  regularSingleCalendarYearOnlyTheseCarriesAndOtherLimitsConfirmed : Bool
  deriving Repr, ToJson, FromJson
structure InheritedReturn where
  succeeded : Bool
  transferorClose : Option California.Date
  successorDays : Nat
  appliedFederal : Nat
  appliedCalifornia : Nat
  appliedAlternative : Nat
  taxes : CompanyTaxes
  deriving Repr, ToJson, DecidableEq

def singleLossBase (c : Corp.Corporation2025) :=
  let ca := c.state
  Payout.commonC c && ca.activities.daysInYear == 365 && c.us.losses.isEmpty &&
    ca.ordinaryNOL+ca.eligibleDisaster+ca.eligibleAMTNOL+ca.eligibleAMTDisaster == 0 &&
    ca.amtAdjustmentAfterSourcing == 0 && ca.aceDifferenceAfterSourcing == 0
def inheritedOperatingTaxes (x : AcquiredLoss) : Option InheritedReturn := do
  let c := x.acquirer
  let d := x.deal
  let year := EnterpriseLaw.calendar25
  guard (x.regularSingleCalendarYearOnlyTheseCarriesAndOtherLimitsConfirmed &&
    singleLossBase c && 2008 ≤ x.lossYear && x.lossYear < 2025 &&
    (actual381 d).valid2025 && d.items38.isEmpty && d.items53.isEmpty && d.part11Credits.isEmpty)
  let succession ← inherits381 d
  let gross ← (Corp.calculate c).toOption
  guard (!gross.protectedTrade && gross.classification != .exempt)
  let taxable := gross.caBeforeLoss.toNat
  let limit := if gross.caNOLSuspended then 0 else firstYearCapacity d year taxable
  let regular := min limit x.californiaAvailable
  let alternative := min limit (min x.stateAMTAvailable ((9*taxable+5)/10))
  let st := {c with state := {c.state with ordinaryNOL := regular,eligibleAMTNOL := alternative}}
  let interim ← (Corp.calculate st).toOption
  let usLimit := firstYearCapacity d year interim.federal.beforeLoss.toNat
  let usNOL := min usLimit x.federalAvailable
  let joint ← (Corp.calculate {st with us := {st.us with losses := [⟨x.lossYear,usNOL⟩]}}).toOption
  guard (joint.california.taxable.toNat+regular == taxable && joint.california.amti.toNat+alternative == taxable)
  let days := if succession.isSome then subsequentDays d year else 0
  return ⟨succession.isSome,succession.bind (·.forcedClose),days,
          joint.federal.loss.old+joint.federal.loss.recent,regular,alternative,companyTaxLines joint⟩

def acquirerLossRule (k : String) (x : AcquiredLoss) : Option (Resolution InheritedReturn) :=
  if ["US:368","US:381","23251","23253","24451"].contains k then
    (inheritedOperatingTaxes x).map fun r => .onlyWhen true r r else none
theorem acquirerLoss_cases (k : String) (q : AcquiredLoss) (r : InheritedReturn) :
    resolve (acquirerLossRule k) q = some r ↔ permits (acquirerLossRule k) q r :=
  prescribed_effect _ _ _

def acquisitionAtMargin (cash : Nat) : AcquiredLoss :=
  let t := cashC 0 0
  let price : Consideration368 :=
    ⟨100000000,80000000-cash,cash,
      ⟨[⟨.recourse 20000000 20000000 true false,.business,0,0,0⟩],false,false,true⟩,false⟩
  let d := middleTransfer (.reorganization .assetsC {t with price})
  ⟨{d with items38 := [],items53 := [],part11Credits := []},
   {Cases.company with operatingProfit := 365000},2017,150000,200000,200000,true⟩
def acquirerNumbers (x : AcquiredLoss) :=
  (inheritedOperatingTaxes x).map fun t =>
    (t.successorDays,t.appliedCalifornia,t.appliedFederal,t.taxes.californiaTax,t.taxes.federalTax)
theorem voting_dollar_reaches_both_returns :
    acquirerNumbers (acquisitionAtMargin 0) = some (184,184000,150000,16000,41790) ∧
    acquirerNumbers (acquisitionAtMargin 1) = some (0,0,0,32266,69874) :=
  by decide +kernel
theorem state_pause_survives_inheritance :
    let y := acquisitionAtMargin 0
    let r := inheritedOperatingTaxes {y with acquirer := {y.acquirer with operatingProfit := 1000000}}
    r.map (fun t => (t.succeeded,t.appliedCalifornia,t.appliedAlternative,t.appliedFederal)) =
      some (true,0,0,150000) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
