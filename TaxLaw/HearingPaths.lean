import TaxLaw.FinalPetition
namespace TaxLaw.Disputes
open SourceReading Procedure Merchants Lean
structure Both where
  previouslyReported : Personal.Input
  taxAuthorityFigures : Personal.Input
  us : Letter
  qualifies150Days : Bool
  ftb : Letter
  askedOralInTimelyProtest : Bool
  ftbActionOnProtest : Option Letter
  ordinarySameBasesNoRebatesPriorAssessmentsSpecialProcedureOrExtensions : Bool
  deriving Repr,ToJson,FromJson
structure Access where
  federalDeficiency : Nat
  proposedStateAdjustment : Nat
  usPetition : Timing
  stateProtest : Timing
  ftbMustReconsider : Bool
  ftbMustGrantOral : Bool
  otaAppealFromStateAction : Option Timing
  deriving Repr,ToJson,DecidableEq
def reviewPetitions (q : Both) : Except String Access := do
  if !q.ordinarySameBasesNoRebatesPriorAssessmentsSpecialProcedureOrExtensions ||
      q.us.validDateMailed.year<2026 || q.ftb.validDateMailed.year<2026 ||
      q.previouslyReported.base.household.filing != q.taxAuthorityFigures.base.household.filing then
    throw "Confirm ordinary and valid notices following the 2025 tax year. Supply holidays and effective filing dates."
  let r ← Personal.calculate q.previouslyReported
  let t ← Personal.calculate q.taxAuthorityFigures
  if !Sanctions.plain r || !Sanctions.plain t || t.federal.line.netTax ≤ r.federal.line.netTax ||
      t.california.netTax ≤ r.california.netTax then throw "Use comparable ordinary proposed income-tax increases."
  let u ← period (outsideUS q.qualifies150Days) q.us
  let c ← period .caNPA q.ftb
  let reconsidered := c.timely == some true
  if (q.ftbActionOnProtest.isSome || q.askedOralInTimelyProtest) && !reconsidered then
    throw "State follow-up requires a timely protest."
  if q.ftbActionOnProtest.any (fun y => q.ftb.legallyFiledAt.any (fun k => k.stamp > y.validDateMailed.stamp)) then
    throw "Notice of Action must follow protest."
  let appeal ← q.ftbActionOnProtest.mapM (period .caNOA)
  return ⟨taxDifference ⟨t.federal.line.netTax.toNat,r.federal.line.netTax.toNat,0,0⟩,
    taxDifference ⟨t.california.netTax.toNat,r.california.netTax.toNat,0,0⟩,u,c,
    reconsidered,reconsidered && q.askedOralInTimelyProtest,appeal⟩
def letters (abroad extra withAppeal late : Bool) : Both :=
  let w := Sanctions.errorWage 25000 false
  let start : Date := ⟨2027,4,1⟩
  let u : Letter := ⟨start,if extra then some ⟨2027,7,2⟩ else none,some ⟨2027,7,1⟩,[]⟩
  let c : Letter := ⟨start,if extra then some ⟨2027,6,2⟩ else none,some ⟨2027,6,2⟩,[⟨2027,5,31⟩]⟩
  let a : Letter := ⟨⟨2027,10,5⟩,none,some ⟨2027,11,if late then 5 else 4⟩,[]⟩
  ⟨w.reported,w.corrected,u,abroad,c,extra,if withAppeal then some a else none,true⟩
theorem more_time :
    ((period .caNPA (letters false true false false).ftb).toOption.bind (·.timely)) = some true ∧
    ((period .caNPA (letters false false false false).ftb).toOption.bind (·.timely)) = some false := by
  decide +kernel
end TaxLaw.Disputes
