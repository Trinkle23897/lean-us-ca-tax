import TaxLaw.SourceReading
import TaxLaw.Households

namespace TaxLaw.Markets
open Lean SourceReading

-- Recognized dollars before netting. Prior depreciation at 25% is
-- part of the long-term gain, not a second item of income.
structure Entry where
  ordinary : Int := 0
  interest : Int := 0
  capital : Capital.Gains := {}
  priorDepreciationAt25 : Nat := 0
  deriving DecidableEq, Repr, ToJson

def categorized (term : Bool) (profit : Int) : Entry :=
  {capital := if term then ⟨0,profit⟩ else ⟨profit,0⟩}
def Entry.net (x : Entry) := x.ordinary+x.interest+x.capital.short+x.capital.long
def Entry.plus (x y : Entry) : Entry :=
  ⟨x.ordinary+y.ordinary,x.interest+y.interest,
   ⟨x.capital.short+y.capital.short,x.capital.long+y.capital.long⟩,
   x.priorDepreciationAt25+y.priorDepreciationAt25⟩
def change (a b : Entry) : Capital.Gains :=
  ⟨b.capital.short-a.capital.short,b.capital.long-a.capital.long⟩
def changeOrd (a b : Entry) := b.ordinary+b.interest-a.ordinary-a.interest

theorem rebase (x y : Entry) :
    x.capital.short+(change x y).short = y.capital.short ∧
    x.capital.long+(change x y).long = y.capital.long ∧
    x.ordinary+x.interest+changeOrd x y = y.ordinary+y.interest := by
  simp only [change,changeOrd]; omega

structure Four (α : Type) where
  federal : α
  form6251 : α
  california : α
  scheduleP : α
  deriving DecidableEq, Repr, FromJson, ToJson
def dual {α : Type} (f s : α) : Four α := ⟨f,f,s,s⟩
def Four.map {α β : Type} (q : Four α) (f : α → β) : Four β :=
  ⟨f q.federal,f q.form6251,f q.california,f q.scheduleP⟩
def Four.all {α : Type} (q : Four α) (ok : α → Bool) :=
  ok q.federal && ok q.form6251 && ok q.california && ok q.scheduleP

-- Pass separate California entries upstream of prior losses and caps.
def bookInput (x : Personal.Input) (q : Four Entry) (other8960 : Int) : Personal.Input :=
  let u := q.federal
  let h := x.base.household
  let p := {h with otherIncome := h.otherIncome+u.ordinary, taxableInterest := h.taxableInterest+u.interest,
                   shortTermGains := h.shortTermGains+u.capital.short,longTermGains := h.longTermGains+u.capital.long}
  let ca := x.base.california
  let adj := Personal.supportAdjustment ca.adjustments (changeOrd u q.california)
  let amt := ca.preferences.otherAdjustments+changeOrd q.california q.scheduleP
  let s := {ca with adjustments := adj, preferences := {ca.preferences with otherAdjustments := amt}}
  {x with base := {x.base with household := p,california := s},
          classes := {unrecaptured := u.priorDepreciationAt25},
          alternativeClasses := {unrecaptured := q.form6251.priorDepreciationAt25},
          otherFederalAMTGains := change u q.form6251,
          otherInvestmentNet := x.otherInvestmentNet+other8960,
          otherFederalAMTI := x.otherFederalAMTI+changeOrd u q.form6251}

def supported (x : Personal.Input) :=
  x.base.california.residence.source?.isNone && !Personal.has2555 x && x.child.isNone &&
  x.investment.isNone && x.investmentLoan?.isNone &&
  x.otherFederalAMTGains == {} && x.classes == {} && x.alternativeClasses == {} &&
  x.option.isNone && x.trade.isNone && x.rollover?.isNone && x.smallStock.isNone
def withBooks (x : Personal.Input) (q : Four Entry) (other8960 : Int) (line13Change := (0:Int)) : Except String Personal.Output := do
  if !supported x then throw "Use a resident return without duplicate market overrides or foreign exclusions."
  if (q.federal.priorDepreciationAt25 > 0 || q.form6251.priorDepreciationAt25 > 0) &&
      (x.base.household.shortTermGains < 0 || x.base.household.longTermGains < 0 || x.prior2024?.isSome) then
    throw "Apply the separate Schedule D unrecaptured gain offsets first."
  Personal.calculateSale (bookInput x q other8960) (change q.federal q.california)
     (change q.federal q.scheduleP) line13Change

def passive (x : Personal.Input) (q : Four Entry) := withBooks x q q.federal.ordinary
def pay (n : Nat) :=
  let x := Cases.baseline
  {x with base := {x.base with household := {x.base.household with wages := (n:Int)}}}
def laterYear (p d : California.Date) := decide ((ISO.afterMonths p 12).stamp < d.stamp)
def possible (a b : California.Date) :=
  a.valid && b.valid && (ISO.afterMonths a 12).valid && a.stamp ≤ b.stamp

end TaxLaw.Markets
