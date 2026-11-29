import TaxLaw.OfficeFinding
import TaxLaw.BusinessDays
namespace TaxLaw.EnterpriseLaw
open Lean
open California (Date)
deriving instance Repr,ToJson,FromJson for Franchise.Passive
def passive (p : Franchise.Passive) := CorpContact.exclusion false
     (.passiveStocksOrBonds p.holdsOrFormedToHoldCorporateStockOrBonds p.trades
        p.onlyReceivesAndDisbursesDividendsOrInterest)
def PassiveOnly (p : Franchise.Passive) :=
   p.holdsOrFormedToHoldCorporateStockOrBonds ∧ ¬p.trades ∧ p.onlyReceivesAndDisbursesDividendsOrInterest
theorem just_holding (p : Franchise.Passive) (r : Bool) :
    some (passive p) = some r ↔ (r ↔ PassiveOnly p) := by
   have a : passive p ↔ PassiveOnly p := CorpContact.inactive_portfolio ..
   rw [←a];grind
structure GroupMember where
   key : Nat
   grossReportableInCents : Nat
   deriving Repr,ToJson,FromJson
structure Events where
   incorporatedHere : Bool
   onlyActivityIRC513d3A : Bool
   daysOrPortions : List Date
   groupIncludingSelf : List GroupMember
   daysAndGroup25105Complete : Bool
   deriving Repr,ToJson,FromJson
def convention (e : Events) : Franchise.Exhibition :=
    ⟨e.onlyActivityIRC513d3A,e.daysOrPortions.eraseDups.length,
     (e.groupIncludingSelf.map GroupMember.grossReportableInCents).sum⟩
def completeEvents (e : Events) :=
    e.daysAndGroup25105Complete && !e.daysOrPortions.isEmpty &&
     e.daysOrPortions.all (fun d => d.valid && d.year == 2025) &&
     !e.groupIncludingSelf.isEmpty && decide (e.groupIncludingSelf.map GroupMember.key).Nodup
def conventionOnly (e : Events) :=
   if completeEvents e then some (Franchise.showEligible e.incorporatedHere (convention e)) else none
def TradeDays (e : Events) :=
    ¬e.incorporatedHere ∧ e.onlyActivityIRC513d3A ∧ e.daysOrPortions.eraseDups.length ≤ 7 ∧
     (e.groupIncludingSelf.map GroupMember.grossReportableInCents).sum ≤ 1000000
theorem group_at_the_show (e : Events) (r : Bool) :
    conventionOnly e = some r ↔ completeEvents e ∧ (r ↔ TradeDays e) := by
   have a : Franchise.showEligible e.incorporatedHere (convention e) ↔ TradeDays e :=
       CorpContact.sole_convention ..
   unfold conventionOnly; rw [←a];grind
-- The Chapter 2 short-period rule does not use mere inactivity
-- to establish that a company lacks separately taxable income.
structure Term where
   first : Date
   last : Date
   didNoBusinessInState : Bool
   deriving Repr,ToJson,FromJson
def duration (p : Term) := civilDay p.last + 1 - civilDay p.first
def validTerm (p : Term) :=
   p.first.valid && p.last.valid && (p.first.year == 2024 || p.first.year == 2025) && p.first.stamp ≤ p.last.stamp &&
     p.last.stamp < (Procedure.months p.first 12).stamp
def formationYear (p : Term) :=
    if validTerm p then some (duration p ≤ 15 && p.didNoBusinessInState) else none
def NoChapterTwo (q : Term) := q.didNoBusinessInState ∧ civilDay q.last < civilDay q.first+15
theorem first_period (p : Term) (v : Bool) :
   formationYear p = some v ↔ validTerm p ∧ (v ↔ NoChapterTwo p) := by
  have k : duration p ≤ 15 ↔ civilDay p.last < civilDay p.first+15 := by unfold duration;omega
  cases e : validTerm p <;> cases v <;> simp [formationYear,NoChapterTwo,e,k] <;> grind
end TaxLaw.EnterpriseLaw
