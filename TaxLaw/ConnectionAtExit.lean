import TaxLaw.BusinessConnection
import TaxLaw.CrossBorderSeller

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open International (Activity Trading Office ForeignClass OutsideItem Connection)
open California (Date)
deriving instance Repr, ToJson, FromJson for Trading, Activity, Office, ForeignClass, OutsideItem, Connection

structure ForeignActivity where
  business : Activity
  item : Connection
  loss : Bool := false
  foreignPayer : Bool := false
  commodityTrade : Bool := false
  reportedInBooks : Bool := false
  equivalentEconomicItem : Bool := false
  ceasedAndDisposedOn : Option (Date × Date) := none
  regulatoryAndCharacterDeterminationsConfirmed : Bool
  deriving Repr, ToJson, FromJson
def tenYearCessation (p : Date × Date) :=
  p.1.valid && p.2.valid2025 && p.1.stamp ≤ p.2.stamp && (ISO.afterMonths p.1 120).valid &&
    p.2.stamp ≤ (ISO.afterMonths p.1 120).stamp
def connectionReady (q : ForeignActivity) :=
  q.regulatoryAndCharacterDeterminationsConfirmed &&
    q.business.usService.all (fun s => s.calendarDays > 0 && s.calendarDays ≤ 365) &&
    (match q.item with
    | .determinedAtEarlierTime on _ =>
        !q.loss && q.ceasedAndDisposedOn.all (fun d => tenYearCessation d == on && d.1.valid && d.2.valid2025 && d.1.stamp ≤ d.2.stamp)
    | .partnerExit _ n _ land => land ≤ n && q.ceasedAndDisposedOn.isNone
    | _ => q.ceasedAndDisposedOn.isNone)
def signedActivity (q : ForeignActivity) (a : Nat) : Int := if q.loss then -(a:Int) else a
def netBusinessConnection (q : ForeignActivity) :=
  if connectionReady q then some (signedActivity q (International.connected q.business q.item)) else none

def tradePresenceRows (q : ForeignActivity) : List Finding :=
  let b := q.business
  let worker := b.usService.any International.shortService
  let agent := b.trading.any (fun t => International.tradingProtected t &&
    t.throughIndependentAgent && !t.fixedOfficeHereForTransactions)
  let own := b.trading.any (fun t => International.tradingProtected t && t.ownAccount && !t.dealer)
  let stock := !q.commodityTrade
  let tell := fun (on : Bool) => instructionIf (on && connectionReady q)
  [tell true "Production includes extraction, manufacture, processing and curing.",
   tell (International.businessUS b) "Engaged in a U.S. trade or business." ++
     reviewIf (!connectionReady q) "Check foreign person, income and gain character, partnership allocation and timing.",
   tell worker "Personal services exception.",
   tell (worker && q.foreignPayer) "Eligible foreign payer without a U.S. business.",
   tell (worker && !q.foreignPayer) "Work for a U.S. payer's qualifying foreign or possession office.",
   tell worker "Temporary nonresident, at most 90 days and $3,000 total.",
   tell (agent && stock) "Independent stock or securities broker exception.",
   tell (own && stock) "Nondealer own-account securities exception.",
   tell (agent && !stock) "Independent commodity broker exception.",
   tell (own && !stock) "Nondealer own-account commodities exception.",
   tell (!stock && (agent || own)) "Qualifying exchange commodity and transaction.",
   tell agent "No U.S. fixed place for the agent's trades during the year."]

def businessConnectionRows (q : ForeignActivity) : List Finding :=
  let c := q.item
  let r := netBusinessConnection q
  let ok := r.isSome
  let here := International.businessUS q.business
  let val := fun (on : Bool) => balanceIf (ok && on) (r.getD 0)
  let out := match c with | .outside a => some a | _ => none
  let outside := out.isSome
  let office := out.any (fun a => International.fixedPlace a.office)
  let controlled := out.any (·.fromMoreThanHalfVotingCompanySpecifiedType)
  let subpart := out.any (·.subpartF)
  let prior := c matches .determinedAtEarlierTime ..
  let period := q.ceasedAndDisposedOn
  let stopped := prior && period.isSome
  let deferred := prior && !stopped
  let part := c matches .partnerExit true ..
  let (real,share,land) := match c with
    | .partnerExit _ a b d => (a,b,d)
    | _ => (0,0,0)
  let gain := ok && part && !q.loss
  let loss := ok && part && q.loss
  [val true,val here,val (!here),
   val (c matches .usPassiveOrCapital ..),val (c matches .usPassiveOrCapital true ..),
   val (c matches .usPassiveOrCapital _ true _),
   instructionIf q.reportedInBooks "Give due regard to how earnings are accounted for through the business.",
   val (c matches .usOther ..),val outside,val (outside && office),
   val (out.any (fun a => a.kind matches .activeIntangibles)),
   val (out.any (fun a => a.kind matches .financialOrTradingEnterprise)),
   val (out.any (fun a => a.kind matches .inventory ..)),
   val (outside && q.equivalentEconomicItem),val (out.any (·.insuranceAttributableUS)),
   val (controlled || subpart),val controlled,val subpart,
   instructionIf outside "Apply office attribution principles.",
   instructionIf office "Actual office or qualifying dependent agent.",
   instructionIf office "Regular business of this kind, with material participation.",
   val office,val deferred,val deferred,
   instructionIf deferred "Attribute to the original transaction or service.",val deferred,
   val stopped,optionalDate (period.map Prod.fst),optionalDate (period.map Prod.snd) ++
     instructionIf (period.any tenYearCessation) "Disposition falls within ten years.",
   val stopped,val part,amountIf (ok && part) (min real share),
   amountIf gain real,amountIf gain share,amountIf (gain && share == 0) 0,
   amountIf loss real,amountIf loss share,amountIf (loss && share == 0) 0,
   instructionIf part "Compute §704 distributive share on the deemed sale at fair market value.",
   amountIf (ok && part) land ++ val part,
   instructionIf part "Include other dispositions of all or part of an interest.",
   instructionIf part "Apply character and deemed-sale regulations."]

def partnerSaleLoss : ForeignActivity :=
  {business := ⟨none,none,false,false,true,false⟩,item := .partnerExit true 85000 63000 13000,
   loss := true,regulatoryAndCharacterDeterminationsConfirmed := true}
theorem exit_overlapping_firpta :
    netBusinessConnection partnerSaleLoss = some (-50000) ∧
    tenYearCessation (⟨2015,8,31⟩,⟨2025,8,31⟩) = true ∧
    tenYearCessation (⟨2015,8,31⟩,⟨2025,9,1⟩) = false := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
