import TaxLaw.ShopReturns
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open Merchants Procedure
deriving instance Repr, FromJson, ToJson for Reporter, ReportOn

inductive FilingEvent where
  | ordinary (x : Reporter)
  | designated (necessaryUnder6455 : Bool) (selectedPeriodEnds : Option Date)
        (refusedRequiredReturnOrData : Bool)
  | details (base : ReportOn) (taxCents : Nat)
  | remittance (returnRequired under6479_3 under6479_31 : Bool) (dueCents : Nat)
  deriving Repr, FromJson, ToJson

inductive FilingDuty where
  | noDutyHere
  | payableToBoardBy (nominalDate : Date)
  | authenticated (sales useTax : Bool) (fileBy : Date) (misdemeanor7153 : Bool)
  | designatedReporting (maySelectOtherPeriod : Bool) (fileBy : Option Date) (misdemeanor7153 : Bool)
  | reportBaseTaxAndRequiredInformation (reportableBaseCents : Option Nat) (taxCents : Nat)
  | fileAndPayTogetherAtOffice (dueCents : Nat)
  | followElectronicProcedure
  deriving Repr, ToJson, DecidableEq

def filingRule (k : String) : ProcedureRule FilingEvent FilingDuty
  | .ordinary x =>
    if !x.d.valid then none
    else if k="6451" then
      some (.onlyWhen true .noDutyHere (.payableToBoardBy (quarterDue x.d)))
    else if k="6452" then
      let use := useReturn x
      let sales := x.sellerOrLiableSales
      let failed := x.failedRequiredReturnOrSupplementOrData
      some (.onlyWhen (sales || use || failed) .noDutyHere
        (.authenticated sales use (quarterDue x.d) failed))
    else none
  | .designated necessary d failed =>
    if k != "6455" || d.any (fun day => !day.valid || !necessary) then none
    else some (.onlyWhen (necessary || failed) .noDutyHere
          (.designatedReporting necessary (d.map (monthEndAfter · 1)) failed))
  | .details x due =>
    if k != "6453" && k != "6457" then none
    else some (.onlyWhen ((k=="6457")==lease x) .noDutyHere
        (.reportBaseTaxAndRequiredInformation (fields x).1 due))
  | .remittance required eft other due =>
    if k != "6454" then none
    else some ⟨required,eft || other,.noDutyHere,.fileAndPayTogetherAtOffice due,.followElectronicProcedure⟩

theorem rental_replaces_gross (x : ReportOn) (tax : Nat) :
  let q := FilingEvent.details x tax
  let v := FilingDuty.reportBaseTaxAndRequiredInformation (fields x).1 tax
  (resolve (filingRule "6453") q=some v ↔ lease x=false) ∧
  (resolve (filingRule "6457") q=some v ↔ lease x=true) := by
  cases h : lease x <;> simp [resolve,filingRule,Resolution.result,Resolution.onlyWhen,h]

def decemberReturn : FilingEvent := .ordinary ⟨⟨2025,12,31⟩,true,false,true,true,false⟩
theorem fourth_quarter :
  resolve (filingRule "6452") decemberReturn=
    some (.authenticated true false ⟨2026,1,31⟩ false) := by decide +kernel

theorem tax_return_obligations (k : String) (x : FilingEvent) (v : FilingDuty) :
    resolve (filingRule k) x=some v ↔ permits (filingRule k) x v :=
  prescribed_effect (filingRule k) x v
end TaxLaw.ReturnsAndCollectionLaw
