import TaxLaw.ExemptReturnsTogether
import TaxLaw.DisallowedIncomeOfCharity

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open EntityIncomeLaw

def unrelatedTaxpayers (s : Status23731 × Nat) : List Finding :=
  let f := imposeCA s.1
  let charge := fun (trust : Bool) =>
    amountIf (s.1.began == 2025 && f == taxedAs trust) (TaxExempt.ordinary true trust s.2)
  [amountIf (f != .outside) s.2,
   instructionIf (f == .corporate) "Apply §23501." ++ charge false,
   instructionIf (f == .fiduciary) "Apply §17041(e)." ++ charge true,
   instructionIf (s.1.began > 1970) "Within the effective period."]

structure StateExemptTrades where
  ordinary : StatementOfTrades
  category : Nat
  exemptCurrently : Bool
  verifiedAfterSpecialExclusionsAndSetAsides : Option Nat
  foreign : Bool
  agriculturalOrHorticultural : Bool
  deriving Repr, ToJson, FromJson

def stateUBTI (s : StateExemptTrades) : Option Nat :=
  if !s.exemptCurrently then none else
  if [7,9,17,20].contains s.category then s.verifiedAfterSpecialExclusionsAndSetAsides
  else (groupedTaxable true s.ordinary).map (·.taxable)

def stateSeparateIncome (s : StateExemptTrades) : List Finding :=
  let x := stateUBTI s
  let special := s.exemptCurrently && [7,9,17,20].contains s.category
  let use := fun (n : Nat) => instructionIf (special && s.category == n)
    (match incorporate (.special n) with | .referTo code => "Apply §" ++ code | _ => "")
  [optionalAmount x ++ reviewIf (s.exemptCurrently && x.isNone) "Check separate activities and special class amounts.",
   instructionIf s.foreign "Omit §512(a)(2). Resolve California scope and sourcing.",
   instructionIf special "Apply §512(a)(3) after exempt-function income, permissible set-asides and direct deductions.",
   use 7,use 9,use 17,use 20,
   instructionIf (s.category == 5 && s.agriculturalOrHorticultural) "Apply §512(d) dues treatment under §23701a."]

def stateTradeTest (p : EntityIncomeLaw.Activity) : List Finding :=
  let ca := separateTrade true p
  [instructionIf ca "Unrelated under the modified §513 test." ++
     instructionIf (ca && !p.regularByEntityOrPartnership) "Regular conduct must be established for ordinary §512 inclusion.",
   instructionIf (ca && !separateTrade false p) "No federal pole rental exception."]

def stateFinancingException (p : DebtLaw × TaxExempt.Financed) : List Finding :=
  let z := partnershipDebt p.1
  let q := p.2
  let f := financed true q
  [optionalAmount (f.map (·.gross)) ++ optionalAmount (f.map (·.costs)) ++
     reviewIf f.isNone "Check use and basis.",
   instructionIf z.propertyWithinDateWindow "Partnership property in P.L. 100-203 §10214 window." ++
     instructionIf z.interestWithinDateWindow "Partnership interest in window.",
   instructionIf (z.edInterestExcludedAsDebt || q.solelyParticipationInterest69980)
     "Exclude the Education Code participation interest from acquisition debt." ++
     reviewIf (z.edInterestExcludedAsDebt && !q.solelyParticipationInterest69980)
       "Confirm remaining debt excludes participation interest."]

def saleByTwoShops (one : Bool) : StateExemptTrades :=
  ⟨storeItems one,3,true,none,false,false⟩

abbrev CharityShops := EntityIncomeLaw.Filing
abbrev BothCharityTaxes := EntityIncomeLaw.TaxOnActivity
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
def recognizedShopsRule (k : String) (x : CharityShops) : Option (Resolution BothCharityTaxes) :=
  if ["US:511","US:512","US:513","23701","23731","23732","23734"].contains k then
    (computeUBIT x).map (fun y => .onlyWhen true y y) else none

theorem recognizedShops_cases (k : String) (x : Filing) (y : TaxOnActivity) :
    resolve (recognizedShopsRule k) x = some y ↔ permits (recognizedShopsRule k) x y := prescribed_effect _ _ _

set_option maxRecDepth 80000 in
theorem a_loss_cannot_cross_silos :
    stateUBTI (saleByTwoShops false) = some 19000 ∧ stateUBTI (saleByTwoShops true) = some 13000 ∧
    (computeUBIT (bothSilos false)).map (fun x => (x.federal.taxable,x.california.taxable)) = some (19000,19000) :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
