import TaxLaw.FranchiseClosingAgreement
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive CivilSettlementsQuestion where
  | ca30459x1 (facts : DisputedSettlement)
  | ca32471 (facts : DisputedSettlement)
  | ca40211 (facts : DisputedSettlement)
  | ca41171 (facts : DisputedSettlement)
  | ca43522 (facts : DisputedSettlement)
  | ca45867 (facts : DisputedSettlement)
  | ca46622 (facts : DisputedSettlement)
  | ca50156x11 (facts : DisputedSettlement)
  | ca55332 (facts : DisputedSettlement)
  | ca60636 (facts : DisputedSettlement)
  | ca7093x5 (facts : DisputedSettlement)
  | ca9271 (facts : DisputedSettlement)
  | ca19442 (facts : DisputedSettlement)
  deriving Repr, ToJson, FromJson

def civilSettlementsPlan : CivilSettlementsQuestion → Plan Effect
  | .ca30459x1 x => disputedSettlementRows "30459.1" "§30455" x
  | .ca32471 x => disputedSettlementRows "32471" "§32455" x
  | .ca40211 x => disputedSettlementRows "40211" "" x
  | .ca41171 x => disputedSettlementRows "41171" "" x
  | .ca43522 x => disputedSettlementRows "43522" "§43651" x
  | .ca45867 x => disputedSettlementRows "45867" "§45982" x
  | .ca46622 x => disputedSettlementRows "46622" "" x
  | .ca50156x11 x => disputedSettlementRows "50156.11" "" x
  | .ca55332 x => disputedSettlementRows "55332" "§55381" x
  | .ca60636 x => disputedSettlementRows "60636" "§60609" x
  | .ca7093x5 x => disputedSettlementRows "7093.5" "§7056" x
  | .ca9271 x => disputedSettlementRows "9271" "§9255" x
  | .ca19442 x => disputedSettlementRows "19442" "Article 2 of Chapter 7, §19542 onward" x

abbrev civilSettlementsRule := readPlan civilSettlementsPlan
theorem civilSettlements_cases (key : String) (x : CivilSettlementsQuestion) (v : Judgments Effect) :
    resolve (civilSettlementsRule key) x = some v ↔ permits (civilSettlementsRule key) x v :=
  prescribed_effect _ _ _

inductive ClosingWithFTBQuestion where
  | ca19441 (facts : ClosingInstrument)
  deriving Repr, ToJson, FromJson

def closingWithFTBPlan : ClosingWithFTBQuestion → Plan Effect
  | .ca19441 x => closingInstrumentRows "19441" x

abbrev closingWithFTBRule := readPlan closingWithFTBPlan
theorem closingWithFTB_cases (key : String) (x : ClosingWithFTBQuestion) (v : Judgments Effect) :
    resolve (closingWithFTBRule key) x = some v ↔ permits (closingWithFTBRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
