import TaxLaw.CheckCorporateRailLiability

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

namespace Railroad
open California (Date)

structure Entrant where
  group : Chains
  memberDuringFiling : Bool
  firstBusinessInCalifornia : Date
  yearOfBusiness : CaliforniaYear
  deriving Repr, ToJson, FromJson

def usable (q : Entrant) :=
  evidence q.group && taxRecords q.yearOfBusiness && q.firstBusinessInCalifornia.valid &&
    q.yearOfBusiness.minimum.contact.year.first.year == 2025

def entered (q : Entrant) :=
  consolidates q.group && q.memberDuringFiling &&
  q.firstBusinessInCalifornia.stamp > 19370827 &&
  q.yearOfBusiness.minimum.contact.year.contains q.firstBusinessInCalifornia &&
  ownFranchise q.yearOfBusiness

def Entry (q : Entrant) :=
  OwnFranchise q.yearOfBusiness ∧
   q.yearOfBusiness.minimum.contact.year.contains q.firstBusinessInCalifornia ∧
   19370827 < q.firstBusinessInCalifornia.stamp ∧ q.memberDuringFiling ∧
   q.group.consolidatedReturnFiled ∧ Affiliation q.group

theorem entering_member (q : Entrant) : entered q ↔ Entry q := by
  simp [entered,Entry,consolidates,both_records,(trade_or_situs q.yearOfBusiness).1]
  grind

inductive FirstCharge where
  | special23151_1b (charge : Charge)
  | noSpecialMeasureUnderAorBUseCurrentChapter2 (charge : Charge)
  | chapter3AndNextPeriodCommencement23224_5 (charge : Charge)
  deriving Repr, DecidableEq, ToJson

def ceasedTradingNow (q : Entrant) :=
  sector q.yearOfBusiness.industry == .corporation && q.yearOfBusiness.lastCessation.any
    (fun c => q.firstBusinessInCalifornia.stamp ≤ c.ceasedOn.stamp &&
       q.yearOfBusiness.minimum.contact.year.contains c.ceasedOn)

def ApplicableB (q : Entrant) :=
  BusinessSector q.yearOfBusiness.industry .corporation ∧ ∃ c, q.yearOfBusiness.lastCessation = some c ∧
     q.yearOfBusiness.minimum.contact.year.contains c.ceasedOn ∧
        q.firstBusinessInCalifornia.stamp ≤ c.ceasedOn.stamp

theorem same_period (q : Entrant) : ceasedTradingNow q ↔ ApplicableB q := by
  simp [ceasedTradingNow,ApplicableB,any_witness,←leasing_exception]
  grind

/-- Paragraph (a) stops before 2000. Paragraph (b) has no end
    date for a general corporation that starts and stops in one year. -/
def memberTax (q : Entrant) : Option FirstCharge :=
  if newlyActive q.yearOfBusiness then
    (amount q.yearOfBusiness .income).map .chapter3AndNextPeriodCommencement23224_5
  else if ceasedTradingNow q then
    (amount q.yearOfBusiness .ordinary).map .special23151_1b
  else (amount q.yearOfBusiness .ordinary).map .noSpecialMeasureUnderAorBUseCurrentChapter2

def CommencementTax (q : Entrant) : FirstCharge → Prop
  | .special23151_1b charge => ¬TradingAfterSourceOnly q.yearOfBusiness ∧ ApplicableB q ∧
       TaxDue q.yearOfBusiness .ordinary charge
  | .noSpecialMeasureUnderAorBUseCurrentChapter2 charge =>
      ¬TradingAfterSourceOnly q.yearOfBusiness ∧ ¬ApplicableB q ∧ TaxDue q.yearOfBusiness .ordinary charge
  | .chapter3AndNextPeriodCommencement23224_5 charge =>
      TradingAfterSourceOnly q.yearOfBusiness ∧ TaxDue q.yearOfBusiness .income charge

theorem historical_cross_reference (q : Entrant) (v : FirstCharge) :
    memberTax q = some v ↔ CommencementTax q v := by
  cases v <;> cases b:ceasedTradingNow q <;> cases s:newlyActive q.yearOfBusiness <;>
     simp [memberTax,CommencementTax,←new_activity,←same_period,b,s,Option.map_eq_some_iff,charged_amount]

def entryGap := "核实合并资格、2025年度、成员初次营业及停业日期和计税数据"

def firstAnnual (q : Entrant) :=
  requireFacts (usable q) entryGap <| if entered q then finding entryGap (memberTax q) else .outside

def NewRailroad (q : Entrant) (v : Outcome FirstCharge) :=
  Supported (usable q) entryGap
    ((¬Entry q ∧ v = .outside) ∨ (Entry q ∧ Finding entryGap (CommencementTax q) v)) v

theorem first_rail_levy (q : Entrant) (v : Outcome FirstCharge) :
    firstAnnual q = v ↔ NewRailroad q v := by
  apply supported Iff.rfl
  rw [←entering_member,←found (historical_cross_reference q)]
  cases entered q <;> simp [eq_comm]

def railStartup := rule NewRailroad firstAnnual first_rail_levy
  ⟨testGroup 80,true,⟨2025,1,1⟩,activeCalifornia nonfinancial⟩

end Railroad
end TaxLaw.CheckCorporate
