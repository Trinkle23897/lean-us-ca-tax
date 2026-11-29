import TaxLaw.LifeCoverage
namespace TaxLaw.ReceiptsLaw
open Lean
open Remuneration
structure ServiceProperty where
  propertyForServices : Bool
  statutory421 : Bool
  trust401aOrAnnuity404a2 : Bool
  noAscertainableOptionAtGrant : Bool
  exerciseOfAscertainableOption : Bool
  life79 : Bool
  rsuItself : Bool
  futureSubstantialServices : Bool
  otherForfeitureRisk : Bool
  canConvey : Bool
  riskFollowsTransferee : Bool
  actionableUnder16b : Bool
  soldArmLengthBeforeAnyTrigger : Bool
  deriving Repr,ToJson,FromJson
inductive Stage where
 | outside | priorDisposition | nonvested | vested
 deriving DecidableEq,Repr,ToJson
def stage83 (p : ServiceProperty) :=
 if !p.propertyForServices || p.statutory421 || p.trust401aOrAnnuity404a2 || p.life79 ||
   p.noAscertainableOptionAtGrant || p.exerciseOfAscertainableOption || p.rsuItself then Stage.outside
 else if p.soldArmLengthBeforeAnyTrigger then .priorDisposition
 else if p.actionableUnder16b || ((p.otherForfeitureRisk || p.futureSubstantialServices) &&
              (!p.canConvey || p.riskFollowsTransferee)) then .nonvested else .vested
def Within83 (p : ServiceProperty) : Prop :=
 p.propertyForServices ∧ ¬p.statutory421 ∧ ¬p.trust401aOrAnnuity404a2 ∧ ¬p.life79 ∧
 ¬p.noAscertainableOptionAtGrant ∧ ¬p.exerciseOfAscertainableOption ∧ ¬p.rsuItself
def Trigger83 (p : ServiceProperty) : Prop :=
 ¬p.actionableUnder16b ∧ ((p.canConvey ∧ ¬p.riskFollowsTransferee) ∨
       (¬p.otherForfeitureRisk ∧ ¬p.futureSubstantialServices))
def Applies83 (p : ServiceProperty) : Stage → Prop
 | .outside => ¬Within83 p
 | .priorDisposition => Within83 p ∧ p.soldArmLengthBeforeAnyTrigger
 | .nonvested => Within83 p ∧ ¬p.soldArmLengthBeforeAnyTrigger ∧ ¬Trigger83 p
 | .vested => Within83 p ∧ ¬p.soldArmLengthBeforeAnyTrigger ∧ Trigger83 p
theorem property_triggers (p : ServiceProperty) (v : Stage) :
 some (stage83 p) = some v ↔ Applies83 p v := by
 cases v <;> simp [stage83,Applies83,Within83,Trigger83] <;> grind
-- Both event dates encode the tests above. §83(c)(4)/§72(w),
-- intra-year sales, restrictions, Reg. §1.83-2 form and consent
-- requirements are resolved separately. No forfeiture in this query.
def employee83 (x : Grant) := if Remuneration.complete x then some (stock x) else none
def PaidOnce (x : Grant) (v : Stock) : Prop :=
 let a := if x.filed.isSome then x.transfer else earlier x.transferable x.riskEnds
 let event := a.filter (fun t => t.day.year ≤ 2025)
 let amount := (event.map (fun t => t.fmv-x.pricePaid)).getD 0
 Remuneration.complete x ∧
 v.usedElection = x.filed.isSome ∧
 v.measured = event.map ISO.Vest.day ∧
 v.wageThisYear = (if event.any (fun t => t.day.year == 2025) then amount else 0) ∧
 v.amountForServiceRecipient = v.wageThisYear ∧
 v.basisAtYearEnd = x.transfer.map (fun _ => amount+x.pricePaid)
theorem dated_stock (x : Grant) (v : Stock) : employee83 x = some v ↔ PaidOnce x v := by
 cases v;simp [employee83,PaidOnce,stock,Remuneration.value,Nat.add_comm];grind
def stockDates (elect : Bool) : Grant :=
 ⟨some ⟨⟨2024,12,31⟩,3300⟩,2500,some ⟨⟨2025,11,15⟩,10000⟩,some ⟨⟨2025,11,22⟩,9000⟩,
  if elect then some ⟨2025,1,30⟩ else none,[],true⟩
def stockRights (actionable : Bool) : ServiceProperty :=
 ⟨true,false,false,false,false,false,false,true,false,true,false,actionable,false⟩
end TaxLaw.ReceiptsLaw
