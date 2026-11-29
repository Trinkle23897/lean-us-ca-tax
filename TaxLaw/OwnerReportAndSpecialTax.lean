import TaxLaw.TransferredFromACCompany
namespace TaxLaw.SubSLaw
open Lean
/-- One already prorated item. "currentYear" is the owner's
    taxable year including the corporation's year-end. -/
structure ReportItem where
 currentYear : Nat
 earlierFinalYearByDeathOrTrustEstateTermination : Option Nat
 grossShare : Nat
 expensesNotSeparate : Nat
 grossNotSeparate : Nat
 characterFromSource : String
 value : Int
 separateMayAffectOwner : Bool
 item702a4or6 : Bool
 fuelCredit34 : Bool
 familyMemberUnder704e2 : Bool
 servicesOrCapital : Bool
 reasonableCompensation : Bool
 deriving Repr,FromJson,ToJson
structure Inclusion where
 year : Nat
 gross : Nat
 ordinary : Int
 suppliedSeparate : Option (String × Int)
 excluded34 : Bool
 adjustmentRequired : Bool
 deriving Repr,DecidableEq,ToJson
def onOwner (q : ReportItem) : Inclusion :=
 ⟨q.earlierFinalYearByDeathOrTrustEstateTermination.getD q.currentYear,
   q.grossShare,(q.grossNotSeparate:Int)-q.expensesNotSeparate,
   if !q.fuelCredit34 && (q.separateMayAffectOwner || q.item702a4or6) then
     some (q.characterFromSource,q.value) else none,q.fuelCredit34,
   q.familyMemberUnder704e2 && q.servicesOrCapital && !q.reasonableCompensation⟩
theorem source_and_year (q : ReportItem) (v : Inclusion) :
 some (onOwner q)=some v ↔
 v.year=q.earlierFinalYearByDeathOrTrustEstateTermination.getD q.currentYear ∧
 v.gross=q.grossShare ∧ v.ordinary+q.expensesNotSeparate=q.grossNotSeparate ∧
 v.excluded34=q.fuelCredit34 ∧
 v.suppliedSeparate=(if ¬v.excluded34 ∧ (q.separateMayAffectOwner ∨ q.item702a4or6)
     then some (q.characterFromSource,q.value) else none) ∧
 (v.adjustmentRequired=true ↔ q.familyMemberUnder704e2 ∧ q.servicesOrCapital ∧ ¬q.reasonableCompensation) := by
 cases v
 simp [onOwner];grind
def finalReport : ReportItem :=
 ⟨2026,some 2025,178000,43000,162000,"US ordinary royalties",16000,true,false,false,true,true,false⟩
structure SpecialItem where
 builtInRatherThanPassive : Bool
 taxFederal : Nat
 taxCalifornia : Nat
 taxableItemsOfThisKind : Nat
 amountGivingTax : Nat
 sameCharacter : String
 deriving Repr,FromJson,ToJson
def memberCharge (ca : Bool) (q : SpecialItem) := if ca then q.taxCalifornia else q.taxFederal
def shareSpecial (ca : Bool) (q : SpecialItem) :=
 let n:=q.amountGivingTax
 let d:=q.taxableItemsOfThisKind
 if d>0 && n≤d then some (q.builtInRatherThanPassive,q.sameCharacter,n*memberCharge ca q,d)
 else none
theorem same_character (ca : Bool) (q : SpecialItem) (v : Bool × String × Nat × Nat) :
 shareSpecial ca q=some v ↔ v.1=q.builtInRatherThanPassive ∧ v.2.1=q.sameCharacter ∧
 v.2.2.2=q.taxableItemsOfThisKind ∧ v.2.2.2>0 ∧ q.amountGivingTax≤v.2.2.2 ∧
 v.2.2.1=q.amountGivingTax*memberCharge ca q := by
 rcases v with ⟨a,b,c,d⟩
 simp [shareSpecial];grind
def taxByKind (a : Bool) : SpecialItem := ⟨a,21000,8840,100000,74000,"interest"⟩
end TaxLaw.SubSLaw
