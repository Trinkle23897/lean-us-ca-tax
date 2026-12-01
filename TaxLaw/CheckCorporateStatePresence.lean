import TaxLaw.CheckCorporateActivities

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck
open California (Date)
open EnterpriseLaw (Nexus Petition Events)

def Dates.dayCount (d : Dates) := civilDay d.last + 1 - civilDay d.first

/-- An order must remain effective through the entire interval of the
    relevant activity. The office evidence is taken at the interval's end. -/
structure OfficeInterval where
  starts : Date
  ends : Petition
  deriving Repr, ToJson, FromJson

def validInterval (y : Dates) (q : OfficeInterval) :=
  y.contains q.starts && y.contains q.ends.asOf && q.starts.stamp ≤ q.ends.asOf.stamp &&
    EnterpriseLaw.verified q.ends

def coversActivity (source : Bool) (q : OfficeInterval) :=
  (EnterpriseLaw.inForce q.ends).any fun d =>
    d.effective.stamp ≤ q.starts.stamp && (if source then d.noChapter3Source else d.noChapter2Business)

def Throughout (source : Bool) (q : OfficeInterval) :=
  ∃ d, EnterpriseLaw.LiveOrder q.ends d ∧ d.effective.stamp ≤ q.starts.stamp ∧
    (if source then d.noChapter3Source else d.noChapter2Business)

theorem granted_before_and_valid_through (source : Bool) (q : OfficeInterval) :
    coversActivity source q ↔ Throughout source q := by
  simp only [Throughout,←EnterpriseLaw.remains_five_years,coversActivity]
  cases EnterpriseLaw.inForce q.ends <;> simp

structure OfficeContacts where
  allActivityAndSitusIntervals : List OfficeInterval
  allSourceIntervals : List OfficeInterval
  deriving Repr, ToJson, FromJson

def OfficeContacts.select (p : OfficeContacts) (source : Bool) :=
  if source then p.allSourceIntervals else p.allActivityAndSitusIntervals

/-- `activeCAForPecuniaryGain` includes transactions attributable to the
    company. Incorporation alone does not defeat the 15-day exception. -/
structure Contacts where
  year : Dates
  nexus : Nexus
  portfolio : Option Franchise.Passive
  exhibits : Option Events
  office : Option OfficeContacts
  deriving Repr, ToJson, FromJson

def supportsContact (x : Contacts) :=
  x.year.ordered && EnterpriseLaw.completeRows x.nexus &&
    x.exhibits.all (fun e => showLedger ⟨x.year,e⟩) &&
    x.office.all fun s =>
      s.allActivityAndSitusIntervals.all (validInterval x.year) &&
        s.allSourceIntervals.all (validInterval x.year)

def orderCovers (x : Contacts) (source : Bool) :=
  x.office.any fun s => !(s.select source).isEmpty && (s.select source).all (coversActivity source)

def exceptBusiness (x : Contacts) :=
  x.portfolio.any EnterpriseLaw.passive ||
    x.exhibits.any (fun e => !e.daysOrPortions.isEmpty && Franchise.showEligible e.incorporatedHere (EnterpriseLaw.convention e)) ||
    orderCovers x false

def exceptSource (x : Contacts) := orderCovers x true

def doing (x : Contacts) :=
  (EnterpriseLaw.createReport x.nexus).doingUnder23101 && !exceptBusiness x

def economicActivity (x : Contacts) :=
  let n := {x.nexus with organizedInCA := false, commerciallyDomiciledCA := false}
  (EnterpriseLaw.createReport n).doingUnder23101 && !exceptBusiness x

def shortDormant (x : Contacts) := x.year.dayCount ≤ 15 && !economicActivity x

def CoveredByOrder (x : Contacts) (source : Bool) :=
  ∃ s, x.office = some s ∧ s.select source ≠ [] ∧ ∀ q ∈ s.select source, Throughout source q

theorem all_activity_dates (x : Contacts) (source : Bool) :
    orderCovers x source ↔ CoveredByOrder x source := by
  cases h : x.office <;>
    simp [CoveredByOrder,orderCovers,h,List.all_eq_true,granted_before_and_valid_through]

def NoOperations (x : Contacts) :=
  (∃ p, x.portfolio = some p ∧ EnterpriseLaw.PassiveOnly p) ∨
  (∃ e, x.exhibits = some e ∧ e.daysOrPortions ≠ [] ∧ EnterpriseLaw.TradeDays e) ∨
    CoveredByOrder x false

def Business (x : Contacts) := EnterpriseLaw.DoesBusiness x.nexus ∧ ¬NoOperations x

def Dormant (x : Contacts) :=
  civilDay x.year.last < civilDay x.year.first + 15 ∧
    (NoOperations x ∨
      (¬x.nexus.activeCAForPecuniaryGain ∧ ¬EnterpriseLaw.Reached x.nexus.amounts .sales ∧
       ¬EnterpriseLaw.Reached x.nexus.amounts .property ∧ ¬EnterpriseLaw.Reached x.nexus.amounts .wages))

theorem any_witness {α : Type} (p : α → Bool) (v : Option α) :
    v.any p ↔ ∃ a, v = some a ∧ p a := by cases v <;> simp

theorem contacts_exclusions (x : Contacts) :
    exceptBusiness x ↔ NoOperations x := by
  have sh (e : Events) : Franchise.showEligible e.incorporatedHere (EnterpriseLaw.convention e) ↔
      EnterpriseLaw.TradeDays e := CorpContact.sole_convention ..
  have pf (p : Franchise.Passive) : EnterpriseLaw.passive p ↔ EnterpriseLaw.PassiveOnly p :=
    (EnterpriseLaw.just_holding p _).mp rfl
  simp [exceptBusiness, NoOperations, ← sh, ← pf, any_witness, or_assoc, all_activity_dates]

theorem source_order (x : Contacts) : exceptSource x ↔ CoveredByOrder x true :=
  all_activity_dates x true

theorem doing_business (x : Contacts) : doing x ↔ Business x := by
  simp [doing, Business, ← contacts_exclusions, ← EnterpriseLaw.affirmative_contact]

theorem no_business_for_fifteen_days (x : Contacts) : shortDormant x ↔ Dormant x := by
  have days : x.year.dayCount ≤ 15 ↔ civilDay x.year.last < civilDay x.year.first + 15 := by
    unfold Dates.dayCount
    omega
  have active : economicActivity x ↔
      (x.nexus.activeCAForPecuniaryGain ∨ EnterpriseLaw.Reached x.nexus.amounts .sales ∨
        EnterpriseLaw.Reached x.nexus.amounts .property ∨ EnterpriseLaw.Reached x.nexus.amounts .wages)
         ∧ ¬NoOperations x := by
    simp [economicActivity, EnterpriseLaw.affirmative_contact, EnterpriseLaw.DoesBusiness, ←contacts_exclusions]
  unfold shortDormant Dormant
  grind

def contactGaps := "Annual contacts, taxable period, attributed factors and exclusion records"

def periodFacts (x : Contacts) : EnterpriseLaw.PeriodRule :=
  ⟨x.year.dayCount,true,shortDormant x,if shortDormant x then 0 else 1⟩

def PeriodFacts (x : Contacts) (r : EnterpriseLaw.PeriodRule) :=
  r.actualDays = civilDay x.year.last + 1 - civilDay x.year.first ∧
    r.taxCanAttachDespiteShortYear23113 ∧
    (Dormant x ↔ r.noChapter2Taxes23114) ∧
    ((Dormant x ∧ r.taxableYearsUsedUnder23153eOrF1 = 0) ∨
     (¬Dormant x ∧ r.taxableYearsUsedUnder23153eOrF1 = 1))

theorem countable_period (x : Contacts) (r : EnterpriseLaw.PeriodRule) :
    periodFacts x = r ↔ PeriodFacts x r := by
  unfold PeriodFacts
  rw [← no_business_for_fifteen_days]
  cases r
  unfold periodFacts Dates.dayCount
  grind

def runPeriod (x : Contacts) :=
  requireFacts (supportsContact x) contactGaps (assess true (shortDormant x) (periodFacts x))

def LawPeriod (x : Contacts) (r : Outcome EnterpriseLaw.PeriodRule) :=
  Supported (supportsContact x) contactGaps (Determination True (Dormant x) (PeriodFacts x) r) r

theorem short_period (x : Contacts) (r : Outcome EnterpriseLaw.PeriodRule) :
    runPeriod x = r ↔ LawPeriod x r :=
  supported Iff.rfl (determines (by simp) (no_business_for_fifteen_days x) (countable_period x) r)

def lateRegistration (day : Nat) : Contacts :=
  ⟨⟨⟨2025,12,day⟩,calendar.last⟩,⟨true,false,false,true,[]⟩,none,none,none⟩

def periodSection : Rule := rule LawPeriod runPeriod short_period (lateRegistration 17)

theorem one_day_can_consume_first_year :
    runPeriod (lateRegistration 17) = .special ⟨15,true,true,0⟩ ∧
    runPeriod (lateRegistration 16) = .ordinary ⟨16,true,false,1⟩ := by decide +kernel

def officeEvent (day : Nat) : OfficeInterval :=
  let on := Date.mk 2025 12 day
  ⟨on, {procurement with
    determinationFTB := some ⟨⟨2020,12,21⟩,false,true,true,true⟩,
    asOf := on, fiscalYearEnd := calendar.last}⟩

theorem transaction_after_order_expired :
    let short := {lateRegistration 17 with
      nexus := ⟨false,false,true,true,[]⟩,
      office := some ⟨[officeEvent 19],[officeEvent 19]⟩}
    runPeriod short = .special ⟨15,true,true,0⟩ ∧
    runPeriod {short with office := some ⟨[officeEvent 19,officeEvent 29],[officeEvent 19]⟩} =
      .ordinary ⟨15,true,false,1⟩ ∧
    ¬exceptSource {short with office := some ⟨[officeEvent 19],[officeEvent 29]⟩} := by decide +kernel

end TaxLaw.CheckCorporate
