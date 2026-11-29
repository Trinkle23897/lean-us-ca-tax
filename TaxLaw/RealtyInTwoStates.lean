import TaxLaw.WhereGainArose
import TaxLaw.MoveCarryover
import TaxLaw.GainsLedger
namespace TaxLaw.ExchangeGainLaw
open Lean
open California (Date)
open Disposition (Findings)
open MoveLoss (Change)
def onSale (d : Date) : Change → Bool
 | .allResident=>true
 | .noResidence=>false
 | .arrive r=>decide (r.stamp≤d.stamp)
 | .leave r=>decide (d.stamp<r.stamp)
structure Follow where
 qualifiedExchange : Findings
 money : Terms
 exchangedFromCA : Bool
 newLandHere : Bool
 netResalePrice : Nat
 closing : Date
 change : Change
 wagesDuringResidence : Nat
 sourceWagesWhenAway : Nat
 outsideWagesWhenAway : Nat
 /-- Verified exchange in 2024 under both codes, unrelated parties,
     taxable resale in 2025. No recapture, special basis, other state
     credit, deductions, losses or competing items. Single filer. -/
 investmentLandPriorGainReportedAndOneUSReturn : Bool
 deriving Repr,ToJson,FromJson
def oldBook (q : Follow) := initial q.money
def bothReturns (q : Follow) :=
 q.investmentLandPriorGainReportedAndOneUSReturn && same q.qualifiedExchange==some true &&
   q.qualifiedExchange.oldUse==.investment && q.qualifiedExchange.newUse==.investment &&
   q.qualifiedExchange.calendar.relinquished.year==2024 && q.qualifiedExchange.calendar.received.year==2024 &&
   q.money.newValue>0 && q.money.otherGiven==0 && q.money.otherReceived==0 &&
   (oldBook q).deferred>0 && q.netResalePrice≥(oldBook q).replacementBasis &&
   q.closing.valid2025 && Markets.possible q.qualifiedExchange.calendar.received q.closing &&
   Markets.laterYear q.qualifiedExchange.calendar.received q.closing
def herePay (x : Follow) := x.wagesDuringResidence+x.sourceWagesWhenAway
def grossPay (x : Follow) := herePay x+x.outsideWagesWhenAway
def sites (p : Follow) : Sites :=
 ⟨p.exchangedFromCA,p.newLandHere,onSale p.closing p.change,(oldBook p).deferred.toNat,
   p.netResalePrice-(oldBook p).replacementBasis⟩
def consistent (q : Follow) (n : Nat) :=
 (n>0 || q.wagesDuringResidence==0 && !(sites q).residentAtSale) &&
 (n<365 || q.sourceWagesWhenAway+q.outsideWagesWhenAway==0 && (sites q).residentAtSale) &&
 n≤365 && bothReturns q && supported (sites q)
def gain (q : Follow) := (sites q).realizedAtSale
def withinState (q : Follow) := taxableGain (sites q)
def otherPropertyGain (q : Follow) := gain q-withinState q
def yearSources (p : Follow) (days : Nat) : Periods :=
 ⟨days,[⟨decide (days>0),p.wagesDuringResidence,0⟩,⟨false,p.sourceWagesWhenAway,p.outsideWagesWhenAway⟩,
     ⟨(sites p).residentAtSale,withinState p,otherPropertyGain p⟩],0,0,5706,0,true⟩
theorem share_of_realty (p : Follow) (n : Nat) (h : consistent p n) :
  Allocation (sites p) (withinState p) ∧
  hereAGI (yearSources p n)=herePay p+withinState p ∧
  totalAGI (yearSources p n)=grossPay p+gain p ∧
  (n≠365 → prorated (yearSources p n)) := by
 have k:=h
 simp only [consistent,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,
   Bool.not_eq_true'] at k
 have w:Allocation (sites p) (withinState p):=(two_places ..).mp (by simp [sourcedSale,k.2,withinState])
 refine ⟨w,?_⟩
 have a:withinState p≤gain p:=w.1
 have b:(sites p).residentAtSale → withinState p=gain p:=by simp [withinState,taxableGain,gain];grind
 simp [yearSources,hereAGI,totalAGI,here,both,prorated,otherPropertyGain,herePay,grossPay];grind

/-- Full same-basis resale. Income due on an earlier year's boot
    belongs to that year. A decline can absorb old deferred gain. -/
theorem dollars_across_years (x : Follow) (h : bothReturns x) :
  (oldBook x).recognized+(gain x:Int)=(oldBook x).realized+x.netResalePrice-x.money.newValue := by
 have q:=Disposition.adjusted_identity (lines x.money) true
 change (oldBook x).recognized+(oldBook x).deferred=(oldBook x).realized ∧
   (oldBook x).replacementBasis+(oldBook x).deferred=(x.money.newValue:Int) at q
 simp only [bothReturns,Bool.and_eq_true,decide_eq_true_eq] at h
 simp only [sites,gain];omega
end TaxLaw.ExchangeGainLaw
