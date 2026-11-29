import TaxLaw.VolumeReports
namespace TaxLaw.StateTrade
open SourceReading Procedure Merchants Lean
inductive Form where
 | incomingVendorBeer | wineGrower | beerManufacturer
 deriving Repr,DecidableEq,ToJson,FromJson
inductive Access where
 | prohibited | mandatory | permitted | checkOtherLaw
 deriving Repr,DecidableEq,ToJson
structure Field where
 form : Form
 filed : Date
 optOutApplies : Bool
 requested : Bool
 naturalPersonTaxpayerNameOrAddress : Bool
 exportPurchasersOrIndividualWineSales : Bool
 otherNondisclosureLaw : Bool
 deriving Repr,ToJson,FromJson
def access (x : Field) : Access :=
 if x.otherNondisclosureLaw || x.exportPurchasersOrIndividualWineSales then .prohibited
 else if x.form==.incomingVendorBeer then .permitted
 else if x.naturalPersonTaxpayerNameOrAddress || x.optOutApplies then .prohibited
 else if x.requested && x.filed.valid &&
     x.filed.year≥(if x.form==.beerManufacturer then 2024 else 2023) then .mandatory
 else .checkOtherLaw
theorem no_id (x : Field) (k : x.form≠.incomingVendorBeer)
 (p : x.naturalPersonTaxpayerNameOrAddress=true) : access x=.prohibited := by
 simp [access,k,p]
theorem opt_out (x : Field) (k : x.form≠.incomingVendorBeer)
 (p : x.optOutApplies=true) : access x=.prohibited := by simp [access,k,p]
def sheet (isName opt : Bool) : Field :=
 ⟨.beerManufacturer,⟨2025,4,1⟩,opt,true,isName,false,false⟩
structure Disclosure where
 result : Access
 deriving DecidableEq,Repr,ToJson
def decision (x : Field) : Disclosure := ⟨access x⟩
def scheduled_32452 : Article "CA:32452" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (boardRequires,electronic,authenticated) := q
    boardRequires && !(electronic && authenticated))⟩
def books_32453 : Article "CA:32453" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (subjectAndNecessary,refusal) := q
    (subjectAndNecessary,subjectAndNecessary && refusal))⟩
def staff_32454 : Article "CA:32454" :=
  ⟨CivicProperty.institution "Board may employ necessary expert and clerical staff."⟩
def exports_32455 : Article "CA:32455" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (wineExportReport,purchasersOrIndividualSales) := q
    wineExportReport && purchasersOrIndividualSales)⟩
def protected_32455_5 : Article "CA:32455.5" :=
  ⟨Stamped.preparer_30455_5.rule⟩
def records_32457 : Article "CA:32457" :=
  ⟨direct (fun x : Field => x.form==.incomingVendorBeer) access⟩
def records_32457_1 : Article "CA:32457.1" :=
  ⟨direct (fun x : Field => x.form==.wineGrower) access⟩
def records_32457_2 : Article "CA:32457.2" :=
  ⟨direct (fun x : Field => x.form==.beerManufacturer) access⟩
def specified_32551 : Article "CA:32551" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (knowingFalse,refusalInspection,failureBooks,falsification) := q
    if knowingFalse || refusalInspection || failureBooks || falsification then some (100,1000,1,6) else none)⟩
def willful_32552 : Article "CA:32552" :=
  ⟨onFacts (fun willfulEvadesOrAttempts : Bool => willfulEvadesOrAttempts)⟩
def divert_32553 : Article "CA:32553" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (taxFreeListedNonbeverage,divertedOrConspiresBeverage) := q
    taxFreeListedNonbeverage && divertedOrConspiresBeverage)⟩
def other_32554 : Article "CA:32554" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (conviction,separatePenalty) := q
    if conviction && !separatePenalty then some (1000,6) else none)⟩
def felony_32555 : Article "CA:32555" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (felonyConviction,separatePenalty) := q
    if felonyConviction && !separatePenalty then some (10000,1170) else none)⟩
def unpaid_32557 : Article "CA:32557" :=
  ⟨onFacts (fun q : Bool × Nat × Bool =>
    let (knowingCoveredConduct,taxValueCents,taxesUnpaid) := q
    knowingCoveredConduct && taxValueCents>50000 && taxesUnpaid)⟩
end TaxLaw.StateTrade
