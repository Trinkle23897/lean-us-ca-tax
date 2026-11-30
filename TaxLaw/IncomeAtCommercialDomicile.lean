import TaxLaw.FullGroupDenominator
import TaxLaw.CompanyBusinessTests

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open CompanyGroupLaw
open Multistate (Allocated Transaction)

def businessSourceRows (x : ReceiptsYear × Interstate) : List Finding :=
  let s := x.1
  let a := s.activity
  let d := definitions x.2
  let r := realized s
  let b := Multistate.business a
  let modern := s.year ≥ 2011
  let excluded := fun (k : Transaction) =>
    amountIf (modern && k == a.kind) (a.cash+a.marketOtherConsideration)
  let sales := fun (whenApplies : Bool) =>
    optionalAmount ((r.filter (fun _ => whenApplies)).map (·.sales))
  [instructionIf true "Use these definitions for §§25120–25139.",
   instructionIf b "Business income.",
   instructionIf d.1 "Principal management and commercial domicile in California.",
   instructionIf d.2.1 "Employee remuneration for personal services is compensation.",
   instructionIf (!b) "Nonbusiness income.",
   sales (!modern) ++ reviewIf r.isNone "Establish gross receipts under the period's law.",
   instructionIf modern "Apply current receipts definition.",
   sales modern,
   optionalAmount ((r.filter (fun _ => modern)).map (·.gross)) ++
     instructionIf modern "No basis or cost subtraction. The following entries state amounts excluded.",
   excluded .principal,excluded .repurchaseLoan,excluded .ownOrTreasuryStock,
   excluded .lawsuit,excluded .agentsProperty,excluded .taxRecovery,excluded .pensionReversion,
   excluded (.capitalContribution false) ++
     instructionIf (modern && a.kind == .capitalContribution true) "Retain securities sold by a dealer.",
   excluded .dischargedDebt,excluded .unrecognizedInventory,
   excluded (.treasuryIntangible false) ++
     instructionIf (modern && a.kind == .treasuryIntangible true) "Principal trading business exception.",
   excluded .intangibleHedgeOfProductPrices,
   instructionIf (modern && b && !Multistate.included a.kind) "Business income survives exclusion of receipts.",
   instructionIf (!modern) "Pre-2011 clarification is nonsubstantive.",
   instructionIf d.2.2 "A state for purposes of this act."]

def allocationDetail (sectionNo : Nat) (x : Allocated) (applicable : Bool) : Finding :=
  let p := taxablePiece sectionNo x
  let r := Multistate.measure x
  ratioIf (applicable && p.isSome) r.here r.total ++
    balanceIf (applicable && p.isSome) ((p.map Prod.snd).getD 0) ++
    reviewIf (applicable && p.isNone) "Check category and measure of use, value or sales."

def rentAssignment (s : Allocated) : List Finding :=
  let movable := match s.category with | .movableRent .. => true | _ => false
  let full := match s.category with
    | .movableRent _ _ noOther => s.commercialDomicileHere && noOther
    | _ => false
  let days := match s.category with | .movableRent d .. => d | _ => none
  let result := allocationDetail 25124 s
  [result (Multistate.controls s.category == 25124 && !movable),
   result movable,result (movable && !full),result full,
   instructionIf (movable && !full && days.isSome) "Weight by physical presence days during rent periods." ++
   instructionIf (movable && !full && days.isNone) "Records or unknown location prevent division. Use place of delivery."]

def capitalAssignment (s : Allocated) : List Finding :=
  let result := allocationDetail 25125 s
  let mobile := match s.category with | .movableGain .. => true | _ => false
  let here := match s.category with | .movableGain h _ => h | _ => false
  let untaxed := match s.category with | .movableGain _ t => !t | _ => false
  let partner := match s.category with | .saleOfPartnership .. => true | _ => false
  let majority := match s.category with | .saleOfPartnership n d .. => 2*n > d | _ => false
  [result (match s.category with | .realGain _ => true | _ => false),
   result mobile,
   instructionIf here "Situs in California.",
   instructionIf (untaxed && s.commercialDomicileHere) "Domiciled in California and untaxed at situs.",
   result (match s.category with | .intangibleGain => true | _ => false),
   result partner ++
     instructionIf (partner && !majority) "Use original cost of tangible partnership property at sale." ++
     instructionIf (partner && majority) "Use partnership sales factor for the immediately preceding full tax period."]

def intangibleLicense (s : RoyaltyPeriod) : List Finding :=
  let a := copyrightOrPatent s
  let divided := s.receiptsPermitDivision && s.recordsShowUse && (patentIncome s).isSome
  let patent := match s.usage with | .patent _ => true | _ => false
  let useHere := reflectsUse s.usage
  let fallback := !s.receiptsPermitDivision || !s.recordsShowUse
  [allocationDetail 25127 a true,
   ratioIf divided (if useHere then s.amountHere else 0) s.totalUsage,
   ratioIf (divided && s.commercialHome) s.usedInUntaxedState s.totalUsage,
   instructionIf (patent && !fallback && useHere) "Patent used in production or its product made here." ++
     instructionIf (patent && fallback) "Assign to commercial domicile.",
   instructionIf (!patent && !fallback && useHere) "Printing or publication originates here." ++
     instructionIf (!patent && fallback) "Assign to commercial domicile."]

def patentPortion : RoyaltyPeriod := ⟨true,.patent true,true,true,10,20,100,4500⟩
def borrowedEquipment : Allocated := ⟨false,.movableRent (some ⟨20,100⟩) true false,2500⟩

theorem partnership_half_uses_original_cost :
    ((taxablePiece 25125 (Multistate.holding 500000)).map Prod.snd) = some 60000 ∧
    ((taxablePiece 25125 (Multistate.holding 500001)).map Prod.snd) = some 20000 := by decide +kernel

theorem royalty_records_recover_nonlocal_use :
    ((patentIncome patentPortion).map Prod.snd) = some 1350 ∧
    ((patentIncome {patentPortion with recordsShowUse := false}).map Prod.snd) = some 4500 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
