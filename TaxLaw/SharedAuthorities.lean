import TaxLaw.ResoldGift
namespace TaxLaw.Sections
open Lean
open California Returns
-- §6151(a),(b)(2),(c) refers to §6302(c). Authorization and
-- timely receipt under prescribed conditions are separate findings.
inductive Office where
  | federalReserve | incorporatedBank | trustCompany | domesticBuildingAndLoan
  | creditUnion | other
  deriving DecidableEq
def possibleAgent (office : Office) (depositaryOrFinancialAgent : Bool) :=
  office == .federalReserve || (office != .other && depositaryOrFinancialAgent)
def received6302 (office : Office) (agent authorized prescribedTimeAndConditions paid : Bool) :=
  possibleAgent office agent && authorized && prescribedTimeAndConditions && paid
def fixedLimit6151 (requiredReturn : Bool) (d : PayDate) (extension otherOverridingDate : Option Date) :=
  let _ := extension
  otherOverridingDate.orElse fun _ =>
    if requiredReturn then payBy d.unextended d.election6014Effective d.notice else none
theorem due_without_assessment (v : PayDate) (extra : Option Date) (ordinary : ¬v.election6014Effective)
    (place : Office) (agent approved terms paid : Bool) :
    fixedLimit6151 true v extra none = some v.unextended ∧
    (received6302 place agent approved terms paid ↔
       possibleAgent place agent ∧ approved ∧ terms ∧ paid) ∧
    ¬received6302 .creditUnion false true true true := by
  simp [fixedLimit6151,payBy,ordinary,received6302,possibleAgent,and_assoc]

open Charity
def inventoryGift (c : Care) (property company tradeFood wholesome : Bool) : CareGift :=
  ⟨property,c.exempt501c3 && !c.privateNonoperating509,c.relatedUse && c.solelyIllNeedyOrInfants,
    !c.exchangesForValue && c.writtenBothUses,satisfiesFDCA c,company,tradeFood,wholesome⟩
theorem resolves_food (q : Care) (p company good : Bool) (v b : Nat) :
    qualifiesCare (inventoryGift q p company false good) = enhancement170 q p company ∧
    qualifiesCare (inventoryGift q p company true good) = enhancement170 q p good ∧
    foodBasis4 true false false v b = v ∧ foodBasis4 true false true v b = 4*b := by
  simp [inventoryGift,enhancement170,qualifiesCare,assurances,foodBasis4]
  grind

open Payout
theorem year_of_acquisition (q : RelatedSale) :
    (noAcquirerEP true q ↔ q.acquisitionStamp ≥ 20150101 ∧ noAcquirerEP false q) ∧
    (q.acquisitionStamp ≥ 20150101 → related true q = related false q) := by
  constructor
  · simp [noAcquirerEP,and_assoc]
  · intro d; simp [related,noAcquirerEP,d]
end TaxLaw.Sections
