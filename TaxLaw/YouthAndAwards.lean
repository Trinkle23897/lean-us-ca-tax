import TaxLaw.TrustReceipt
namespace TaxLaw.ReceiptsLaw
open Lean
open Definitions Listed
deriving instance Repr,ToJson,FromJson for Payee
structure Performer where
  service : Payee
  parent : Bool
  servicesByRightAndDuty : Bool
  unpaidAssessedChapter1TaxSolelyAttributableTo73a : Nat
  deriving Repr,ToJson,FromJson
structure Children where
  childIncome : Nat
  parentIncome : Nat
  childCosts : Nat
  assessedAgainstParentUS : Nat
  deriving Repr,ToJson,DecidableEq
-- §6201(c) deems an unpaid amount already assessed. This does
-- not create gross income to the parent. No CA assessment assumed.
def earned73 (ca : Bool) (x : Performer) : Children :=
  let (c,p,s,_) := earnedByChild x.service
  ⟨c,p,s,if !ca && (x.parent || x.servicesByRightAndDuty) then
                    x.unpaidAssessedChapter1TaxSolelyAttributableTo73a else 0⟩
theorem also_assessed (ca : Bool) (x : Performer) (v : Children) :
 some (earned73 ca x) = some v ↔
 v.childIncome = x.service.receiptForChildServices ∧ v.parentIncome = 0 ∧
 v.childCosts = x.service.attributableSpendingSolelyUnderA ∧
 (if ca ∨ (¬x.parent ∧ ¬x.servicesByRightAndDuty) then v.assessedAgainstParentUS = 0
   else v.assessedAgainstParentUS = x.unpaidAssessedChapter1TaxSolelyAttributableTo73a) := by
  cases v; simp [earned73,earnedByChild];grind
def singer : Performer := ⟨⟨44000,false,450⟩,true,true,550⟩

-- Eligible award types and deductible cost under §274(j) are
-- resolved first, including what an exempt employer could deduct.
-- For §74(d), eligibility means an Olympic/Paralympic medal or USOC
-- competition prize money. Coordinate AGI under (d)(2)(B).
structure Trophy where
 type : Award
 value : Nat
 calculatingAGIFor : Option Nat
 deriving Repr,ToJson,FromJson
def ordered74 (x : Trophy) :=
 let special := x.calculatingAGIFor.any (fun n => [85,86,135,137,219,221,469].contains n)
 match x.type with
 | .olympicOrParalympic _ _ => if special then 0 else award x.value x.type
 | _ => award x.value x.type
-- Code 85 above means §85(c).
def Valued (x : Trophy) (v : Nat) : Prop :=
 match x.type with
 | .prize => v = x.value
 | .listedAchievement a b c => if a ∧ b ∧ c then v = 0 else v = x.value
 | .excluded117 | .deMinimis132 => v = 0
 | .employee274j c d => if c ≤ d then v = 0 else
    let u := min x.value (c-d)
    let w := x.value-d
    u ≤ v ∧ w ≤ v ∧ (v = u ∨ v = w)
 | .olympicOrParalympic income sep =>
    if (sep ∧ income > 500000 ∨ ¬sep ∧ income > 1000000) ∧
       x.calculatingAGIFor.getD 0 ∉ [85,86,135,137,219,221,469] then v=x.value else v=0
theorem prize_exceptions (x : Trophy) (v : Nat) :
  some (ordered74 x) = some v ↔ Valued x v := by
  cases h : x.type <;> simp [ordered74,Listed.award,Valued,h]
  case olympicOrParalympic income sep => cases x.calculatingAGIFor <;> simp <;> grind
  all_goals grind
def medal (prior : Bool) : Trophy :=
  ⟨.olympicOrParalympic 1000001 false,37500,if prior then some 86 else none⟩
end TaxLaw.ReceiptsLaw
