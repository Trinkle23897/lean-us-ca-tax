import TaxLaw.MarketEntries
import TaxLaw.EvidenceUse
import TaxLaw.QuarterAmendment

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

/- Statutory categories and adjudicated findings are external facts.
   P.L. 119-21 §70436(d) preserves the prior schedule through 2025. -/
inductive Ch53Category where
  | outside | excludedG | paragraphB | paragraphC | paragraphD | paragraphE | paragraphF | otherCovered
  deriving Repr, DecidableEq, ToJson, FromJson
inductive Ch53Event where
  | neither | s5811 | s5821
  deriving Repr, DecidableEq, ToJson, FromJson
inductive Ch53Trade where
  | none | dealer | importer | manufacturer
  deriving Repr, DecidableEq, ToJson, FromJson
inductive Ch53Exemption where
  | ordinary | a52 | b52 | c52 | d52 | e52 | a53 | b53 | s5854
  deriving Repr, DecidableEq, ToJson, FromJson
inductive Ch53Review where
  | first | second | third | proviso
  deriving Repr, DecidableEq, ToJson, FromJson
inductive Ch53Finding where
  | pA | pB | pC | pD | pE | pF | pG | pH | pI | pJ | pK | pL
  deriving Repr, DecidableEq, ToJson, FromJson
deriving instance Repr, ToJson, FromJson for HistoricalLevies.Proceeding
structure Chapter53File where
  day : California.Date
  certifiedClass : Ch53Category
  event : Ch53Event
  units : Nat
  trade : Ch53Trade := .none
  places : Nat := 0
  groupReceiptsCents : Nat := 0
  exclusivelyUS : Bool := false
  approvedForPeriod : Bool := false
  approvedEvent : Bool := false
  prescribedExemptionApplication : Bool := false
  finding : Ch53Exemption := .ordinary
  certified5845h : Bool := false
  usRegistryScope : Bool := false
  preExistingRegistration : Bool := false
  registered : Bool := false
  missingIdentifier : Bool := false
  importQuestion : Bool := false
  certified5844 : Option Ch53Review := none
  proceeding : HistoricalLevies.Proceeding := ⟨false,false,false,false,false⟩
  established5861 : List Ch53Finding := []
  involvedInChapterViolation : Bool := false
  forfeited : Bool := false
  remissionOrMitigation : Bool := false
  deriving Repr, ToJson, FromJson
def ch53Subject (x : Chapter53File) :=
  x.certifiedClass != .outside && x.certifiedClass != .excludedG
structure Ch53Assessment where
  amended : Bool
  eventTax : Nat
  exempt5852 : Bool
  exempt5853 : Bool
  occupationTax : Nat
  businessExemption : Bool
  registry : Bool
  protectedEvidence : Bool
  subjectToForfeit : Bool
  gsa : Bool
  deriving Repr, DecidableEq, ToJson
def chapter53Bill (x : Chapter53File) : Ch53Assessment :=
  let m := x.event == .s5821
  let t := x.event == .s5811
  let c := x.certifiedClass
  let scope := ch53Subject x
  let approved := x.prescribedExemptionApplication && scope
  let e2 := approved && ((t && (x.finding == .a52 || x.finding == .d52 ||
    (x.finding == .e52 && x.certified5845h))) || (m && (x.finding == .b52 || x.finding == .c52)))
  let e3 := approved && ((t && x.finding == .a53) || (m && x.finding == .b53))
  let p : HistoricalLevies.Assessment :=
    ⟨x.day,m,c == .paragraphE,e2,e3,t && x.finding == .s5854,if scope && (t || m) then x.units else 0⟩
  let amended := HistoricalLevies.amended x.day
  let tax := if amended && c != .paragraphB && c != .paragraphF then 0 else HistoricalLevies.priorDollars p
  let exempt := x.trade != .none && HistoricalLevies.businessRelief x.exclusivelyUS x.approvedForPeriod
  let places := if x.trade == .none then 0 else x.places
  let business := HistoricalLevies.industry (places,x.trade == .dealer,x.groupReceiptsCents,x.exclusivelyUS,x.approvedForPeriod)
  ⟨amended,tax,e2,e3,business,exempt,scope && x.usRegistryScope,
   HistoricalLevies.excludedUnder5848 x.proceeding,scope && x.involvedInChapterViolation,
   x.forfeited && !x.remissionOrMitigation⟩
def priceChapter53 (x : Chapter53File) : Option Ch53Assessment := do
  guard (x.day.valid && (x.day.year == 2025 || x.day.year == 2026))
  return chapter53Bill x
def chapter53Sample : Chapter53File :=
  {day := ⟨2025,12,31⟩, certifiedClass := .paragraphE, event := .s5811, units := 2,
   trade := .dealer, places := 1, usRegistryScope := true, proceeding := ⟨true,true,true,true,false⟩}
def chapter53Maker := { chapter53Sample with event := .s5821 }
theorem chapter53_quarter_transition :
    (chapter53Bill chapter53Sample).eventTax = 10 ∧
    (chapter53Bill chapter53Maker).eventTax = 400 ∧
    (chapter53Bill {chapter53Maker with day := ⟨2026,1,1⟩}).eventTax = 0 ∧
    (chapter53Bill {chapter53Maker with day := ⟨2026,1,1⟩, certifiedClass := .paragraphB}).eventTax = 400 :=
  by decide +kernel
theorem required_information_protection :
    (chapter53Bill chapter53Sample).protectedEvidence &&
    !(chapter53Bill {chapter53Sample with proceeding := ⟨true,true,true,true,true⟩}).protectedEvidence :=
  by decide +kernel

def chapter53OccupationRows (x : Chapter53File) : TradeRows :=
  let v := chapter53Bill x
  let business := x.trade != .none

  [[valueIf true v.occupationTax, dateIf business ⟨x.day.year,7,1⟩],
   [valueIf (business && x.trade != .dealer) v.occupationTax],
   [valueIf (business && x.trade == .dealer) v.occupationTax],
   [valueIf (x.groupReceiptsCents < 50000000 && business && !v.businessExemption) 500],
   [ratioIf business x.groupReceiptsCents 100],
   [ratioIf business x.groupReceiptsCents 100]]

def chapter53TransferTaxRows (x : Chapter53File) : TradeRows :=
  let v := chapter53Bill x
  let t := x.event == .s5811
  let c53 := x.certifiedClass
  let covered := ch53Subject x
  let c := c53 == .paragraphB || c53 == .paragraphF
  let newSchedule := HistoricalLevies.amended x.day
  let fee (b : Bool) := valueIf (b && covered) v.eventTax

  [[fee t],
   [fee (t && newSchedule && c)],
   [fee (t && newSchedule && !c)],
   [traceIf (t && v.eventTax > 0) "Transferor bears tax"],
   [traceIf (t && v.eventTax > 0) "Prescribed stamp"]]

def chapter53ApprovalRows (x : Chapter53File) : TradeRows :=
  let t := x.event == .s5811
  let covered := ch53Subject x

  [[traceIf (t && covered) "Statutory approval and registration required"],
   [traceIf (t && covered && !x.approvedEvent) "No possession pending approval"]]

def chapter53MakingTaxRows (x : Chapter53File) : TradeRows :=
  let v := chapter53Bill x
  let m := x.event == .s5821
  let c53 := x.certifiedClass
  let covered := ch53Subject x
  let c := c53 == .paragraphB || c53 == .paragraphF
  let newSchedule := HistoricalLevies.amended x.day
  let fee (b : Bool) := valueIf (b && covered) v.eventTax

  [[fee m],
   [fee (m && newSchedule && c)],
   [fee (m && newSchedule && !c)],
   [traceIf (m && v.eventTax > 0) "Maker bears tax"],
   [traceIf (m && v.eventTax > 0) "Prescribed stamp"]]

def chapter53RegistryRows (x : Chapter53File) : TradeRows :=
  let v := chapter53Bill x
  let reg := v.registry
  let ok (b : Bool) := traceIf b "Certified statutory category"

  [[traceIf reg "Central registry"],
   [traceIf reg "Property identification"],
   [traceIf reg "Date of registration"],
   [traceIf reg "Identity and address of entitled person"],
   [traceIf reg "Statutory registration and regulated notice duties"],
   [traceIf reg "Statutory registration and regulated notice duties"],
   [ok x.preExistingRegistration],
   [traceIf (reg && x.registered) "Retain and provide proof"]]

def chapter53IdentityRows (x : Chapter53File) : TradeRows :=
  let c53 := x.certifiedClass
  let covered := ch53Subject x

  [[traceIf (covered && c53 != .paragraphF) "Regulated identification"],
   [traceIf (covered && c53 != .paragraphF && x.missingIdentifier) "Administrative identification requirement"],
   [traceIf (covered && c53 == .paragraphF) "Separate prescribed identification"]]

def chapter53ImportRows (x : Chapter53File) : TradeRows :=
  let covered := ch53Subject x
  let ok (b : Bool) := traceIf b "Certified statutory category"

  [[traceIf (covered && x.importQuestion) "Import restriction"],
   [ok (covered && x.importQuestion && x.certified5844 == some .first)],
   [ok (covered && x.importQuestion && x.certified5844 == some .second)],
   [ok (covered && x.importQuestion && x.certified5844 == some .third)],
   [ok (covered && x.importQuestion && x.certified5844 == some .proviso)]]

def chapter53ScopeRows (x : Chapter53File) : TradeRows :=
  let m := x.event == .s5821
  let t := x.event == .s5811
  let c53 := x.certifiedClass
  let covered := ch53Subject x
  let ok (b : Bool) := traceIf b "Certified statutory category"

  [[ok covered],
   [ok covered],
   [ok (c53 == .paragraphB)],
   [ok (c53 == .paragraphC)],
   [ok (c53 == .paragraphD)],
   [ok (c53 == .paragraphE)],
   [ok (c53 == .paragraphF)],
   [ok (c53 == .excludedG)],
   [ok x.certified5845h],
   [ok m],
   [ok t],
   [ok (x.trade == .dealer)],
   [ok (x.trade == .importer)],
   [ok (x.trade == .manufacturer)]]

def chapter53EvidenceRows (x : Chapter53File) : TradeRows :=
  let v := chapter53Bill x

  [[traceIf v.protectedEvidence "Excluded use in proceeding"],
   [traceIf x.proceeding.falseInformationCharge "False-information exception"]]

def chapter53BusinessExemptionRows (x : Chapter53File) : TradeRows :=
  let v := chapter53Bill x
  let ok (b : Bool) := traceIf b "Certified statutory category"

  [[ok v.businessExemption],
   [dateIf v.businessExemption ⟨x.day.year,7,1⟩]]

def chapter53EventExemptionRows (x : Chapter53File) : TradeRows :=
  let v := chapter53Bill x
  let ok (b : Bool) := traceIf b "Certified statutory category"

  [[ok (v.exempt5852 && x.finding == .a52)],
   [ok (v.exempt5852 && x.finding == .b52)],
   [ok (v.exempt5852 && x.finding == .c52)],
   [ok (v.exempt5852 && x.finding == .d52)],
   [ok (v.exempt5852 && x.finding == .e52)],
   [ok (v.exempt5852 && x.prescribedExemptionApplication)]]

def chapter53LocalAgencyRows (x : Chapter53File) : TradeRows :=
  let v := chapter53Bill x
  let m := x.event == .s5821
  let t := x.event == .s5811
  let ok (b : Bool) := traceIf b "Certified statutory category"

  [[ok (v.exempt5853 && t)],
   [ok (v.exempt5853 && m)],
   [ok v.exempt5853]]

def chapter53ViolationRows (x : Chapter53File) : TradeRows :=


  [[countIf (!x.established5861.isEmpty) x.established5861.eraseDups.length],
   [traceIf (x.established5861.contains .pA) "Prohibited act"],
   [traceIf (x.established5861.contains .pB) "Prohibited act"],
   [traceIf (x.established5861.contains .pC) "Prohibited act"],
   [traceIf (x.established5861.contains .pD) "Prohibited act"],
   [traceIf (x.established5861.contains .pE) "Prohibited act"],
   [traceIf (x.established5861.contains .pF) "Prohibited act"],
   [traceIf (x.established5861.contains .pG) "Prohibited act"],
   [traceIf (x.established5861.contains .pH) "Prohibited act"],
   [traceIf (x.established5861.contains .pI) "Prohibited act"],
   [traceIf (x.established5861.contains .pJ) "Prohibited act"],
   [traceIf (x.established5861.contains .pK) "Prohibited act"],
   [traceIf (x.established5861.contains .pL) "Prohibited act"]]

def chapter53ForfeitureRows (x : Chapter53File) : TradeRows :=
  let v := chapter53Bill x

  [[traceIf v.subjectToForfeit "Subject to seizure and forfeiture"],
   [traceIf x.forfeited "No public sale", traceIf v.gsa "GSA disposition"]]

def chapter53AdministrationCalcRule (k : String) (x : Chapter53File) : Option (Resolution Ch53Assessment) := do
  guard (["US:5801","US:5811","US:5812","US:5821","US:5841","US:5842","US:5844","US:5845","US:5848","US:5851","US:5852","US:5853","US:5861","US:5872"].contains k)
  let r ← priceChapter53 x
  return .onlyWhen true r r

theorem chapter53AdministrationCalc_exact (k : String) (x : Chapter53File) (r : Ch53Assessment) :
    resolve (chapter53AdministrationCalcRule k) x = some r ↔ permits (chapter53AdministrationCalcRule k) x r :=
  prescribed_effect _ _ _

inductive Chapter53AdministrationQuestion where
  | chapter53Occupation (facts : Chapter53File)
  | chapter53TransferTax (facts : Chapter53File)
  | chapter53Approval (facts : Chapter53File)
  | chapter53MakingTax (facts : Chapter53File)
  | chapter53Registry (facts : Chapter53File)
  | chapter53Identity (facts : Chapter53File)
  | chapter53Import (facts : Chapter53File)
  | chapter53Scope (facts : Chapter53File)
  | chapter53Evidence (facts : Chapter53File)
  | chapter53BusinessExemption (facts : Chapter53File)
  | chapter53EventExemption (facts : Chapter53File)
  | chapter53LocalAgency (facts : Chapter53File)
  | chapter53Violation (facts : Chapter53File)
  | chapter53Forfeiture (facts : Chapter53File)
  deriving Repr, ToJson, FromJson

def chapter53AdministrationPlan : Chapter53AdministrationQuestion → Plan TradeEffect
  | .chapter53Occupation x => ⟨"US:5801",chapter53OccupationRows x⟩
  | .chapter53TransferTax x => ⟨"US:5811",chapter53TransferTaxRows x⟩
  | .chapter53Approval x => ⟨"US:5812",chapter53ApprovalRows x⟩
  | .chapter53MakingTax x => ⟨"US:5821",chapter53MakingTaxRows x⟩
  | .chapter53Registry x => ⟨"US:5841",chapter53RegistryRows x⟩
  | .chapter53Identity x => ⟨"US:5842",chapter53IdentityRows x⟩
  | .chapter53Import x => ⟨"US:5844",chapter53ImportRows x⟩
  | .chapter53Scope x => ⟨"US:5845",chapter53ScopeRows x⟩
  | .chapter53Evidence x => ⟨"US:5848",chapter53EvidenceRows x⟩
  | .chapter53BusinessExemption x => ⟨"US:5851",chapter53BusinessExemptionRows x⟩
  | .chapter53EventExemption x => ⟨"US:5852",chapter53EventExemptionRows x⟩
  | .chapter53LocalAgency x => ⟨"US:5853",chapter53LocalAgencyRows x⟩
  | .chapter53Violation x => ⟨"US:5861",chapter53ViolationRows x⟩
  | .chapter53Forfeiture x => ⟨"US:5872",chapter53ForfeitureRows x⟩

abbrev chapter53AdministrationRule := readPlan chapter53AdministrationPlan
theorem chapter53Administration_cases (k : String) (x : Chapter53AdministrationQuestion) (v : Judgments TradeEffect) :
    resolve (chapter53AdministrationRule k) x = some v ↔ permits (chapter53AdministrationRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
