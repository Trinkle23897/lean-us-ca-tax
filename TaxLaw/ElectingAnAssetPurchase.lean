import TaxLaw.RecentTargetStock
import TaxLaw.ShareholderReorganization

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)

inductive SellingSide where
  | ordinary | consolidated | domesticAffiliate | sCorporation
  deriving Repr, DecidableEq, FromJson, ToJson
structure BindingAcquisition where
  entered : Date
  bindingThroughout : Bool
  deriving Repr, FromJson, ToJson
structure Election338 where
  corporateBuyerAndTarget : Bool
  history : List StockOnDay
  form8023 : Option Date
  side : SellingSide := .ordinary
  groupOrAffiliateOrSShareholdersSellRequiredInterest : Bool := false
  allRequiredSignaturesIncludingRetainingSOwners : Bool
  gainRecognitionStatement : Bool := false
  qualifyingForeignPartiesUnderReg13382e1 : Bool := false
  triggeringTaxYearClose : Option Date := none
  affectedUSPersonsMustBeNotified : Bool := false
  allRequiredNoticesGivenBy : Option Date := none
  holidays : List Date := []
  contract : Option BindingAcquisition := none
  -- Includes intervening dates when redemptions, relative values,
  -- affiliated holdings or expiration of windows affect ownership.
  allDatesRelationshipsAndFormalitiesWithoutSpecialReliefVerified : Bool
  deriving Repr, ToJson, FromJson
def purchaseDay (x : Election338) :=
  if x.corporateBuyerAndTarget then firstTargetDay x.history else none
def oldBindingContract (x : Election338) :=
  x.contract.any (fun c => c.entered.stamp < 20190701 && c.bindingThroughout)
def verified338 (x : Election338) :=
  let dates := x.history.map (fun s => s.day.stamp)
  x.allDatesRelationshipsAndFormalitiesWithoutSpecialReliefVerified && !x.history.isEmpty &&
    dates.eraseDups.length == dates.length && x.history.all validTargetStock &&
    x.form8023.all Date.valid && x.triggeringTaxYearClose.all Date.valid &&
    x.allRequiredNoticesGivenBy.all Date.valid && x.holidays.all Date.valid &&
    x.contract.all (fun a => a.entered.valid && (purchaseDay x).all (fun s => a.entered.stamp ≤ s.day.stamp))
def formDeadline338 (x : Election338) (d : Date) : Option Date := do
  let limit := ISO.afterMonths d 36
  let raw ← if x.qualifyingForeignPartiesUnderReg13382e1 then do
      guard (x.side == .ordinary && limit.valid)
      let some y := x.triggeringTaxYearClose | pure limit
      guard (d.stamp ≤ y.stamp)
      let short := California.Statute.plusDays 180 y
      pure (if short.stamp < limit.stamp then short else limit)
    else pure (Reorg.deadline d)
  Returns.following raw x.holidays
def latestForeignNotice (x : Election338) (on : Date) : Option Date := do
  let filed ← x.form8023
  guard x.affectedUSPersonsMustBeNotified
  let late := California.Statute.plusDays 120 on
  Returns.following (if late.stamp > filed.stamp then late else filed) x.holidays
def notified338 (x : Election338) (on : Date) :=
  !x.affectedUSPersonsMustBeNotified || (latestForeignNotice x on).any (fun endDay =>
    x.allRequiredNoticesGivenBy.any (fun n => n.stamp ≤ endDay.stamp))
structure Decision338 where
  acquired : Date
  periodStart : Date
  due : Date
  elected : Bool
  joint : Bool
  gainOnOldShares : Bool
  stateBound : Bool
  deriving DecidableEq, Repr, ToJson
def decision338 (x : Election338) : Option Decision338 := do
  guard (verified338 x)
  let t ← purchaseDay x
  let due ← formDeadline338 x t.day
  let joint := x.side != .ordinary
  let form := x.form8023.any (fun k => t.day.stamp ≤ k.stamp && k.stamp ≤ due.stamp)
  let made := form && x.allRequiredSignaturesIncludingRetainingSOwners &&
    (!joint || x.groupOrAffiliateOrSShareholdersSellRequiredInterest) && notified338 x t.day
  return ⟨t.day,purchasePeriod338 t,due,made,made && joint,made && (joint || x.gainRecognitionStatement),
    Reorg.sameState t.day.stamp (oldBindingContract x)⟩
def californiaFollows338 (x : Election338) : Option Bool := do
  let d ← decision338 x
  guard d.stateBound
  return d.elected
def excludesFrom6655 (d : Decision338) := d.elected && !d.joint

def targetAfterRedemption : Election338 :=
  {corporateBuyerAndTarget := true,history := redemptionTarget false,form8023 := some ⟨2026,4,15⟩,
   allRequiredSignaturesIncludingRetainingSOwners := true,
   allDatesRelationshipsAndFormalitiesWithoutSpecialReliefVerified := true}
def sellingSOwners (consent : Bool) : Election338 :=
  {targetAfterRedemption with
    side := .sCorporation,groupOrAffiliateOrSShareholdersSellRequiredInterest := true,
    allRequiredSignaturesIncludingRetainingSOwners := consent}
theorem invalid_joint_election_cannot_become_ordinary :
    californiaFollows338 targetAfterRedemption = some true ∧
    californiaFollows338 {targetAfterRedemption with form8023 := some ⟨2026,4,16⟩} = some false ∧
    californiaFollows338 (sellingSOwners false) = some false ∧
    (decision338 (sellingSOwners true)).any (fun d => d.gainOnOldShares && !excludesFrom6655 d) :=
  by decide +kernel
theorem continuously_binding_exception :
    let treatment := fun date binding =>
      californiaFollows338 {targetAfterRedemption with contract := some ⟨date,binding⟩}
    treatment ⟨2019,6,30⟩ true = none ∧ treatment ⟨2019,6,30⟩ false = some true ∧
    treatment ⟨2019,7,1⟩ true = some true := by decide +kernel
def foreignBuyerTrigger : Election338 :=
  {targetAfterRedemption with
    qualifyingForeignPartiesUnderReg13382e1 := true,triggeringTaxYearClose := some ⟨2025,12,31⟩,
    form8023 := some ⟨2026,6,29⟩}
theorem days_after_trigger_and_notice :
    (decision338 foreignBuyerTrigger).map (fun d => (d.due.stamp,d.elected)) = some (20260629,true) ∧
    (decision338 {foreignBuyerTrigger with form8023 := some ⟨2026,6,30⟩}).any (fun d => !d.elected) ∧
    (latestForeignNotice {targetAfterRedemption with
      affectedUSPersonsMustBeNotified := true,form8023 := some ⟨2025,9,1⟩} ⟨2025,7,1⟩).map Date.stamp = some 20251029 :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
