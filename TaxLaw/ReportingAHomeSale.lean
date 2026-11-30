import TaxLaw.ClosingStatements
import TaxLaw.ReturnDates
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open ReturnsData

inductive Responsible where
 | closingAgent | mortgageLender | sellersAgent | buyersAgent | otherwiseDesignated
 deriving Repr, DecidableEq, ToJson, FromJson

structure Participants where
  validWrittenDesignation : Option Responsible
  hasCloser : Bool
  mortgageLender : Bool
  sellersAgent : Bool
  buyersAgent : Bool
  regulatorDesignated : Bool
  deriving Repr, ToJson, FromJson

def defaultReporter (p : Participants) : Option Responsible :=
  if p.hasCloser then some .closingAgent
  else if p.mortgageLender then some .mortgageLender
  else if p.sellersAgent then some .sellersAgent
  else if p.buyersAgent then some .buyersAgent
  else if p.regulatorDesignated then some .otherwiseDesignated
  else none

def reporter (p : Participants) := p.validWrittenDesignation.orElse fun _ => defaultReporter p

/-- 2025 Form 1099-S instructions. Test the certification separately
    for each seller against the sale price of the whole residence. -/
structure Assurance where
  acceptableFormatSignedUnderPerjury : Bool
  principalResidence : Bool
  full121Exclusion : Bool
  noNonqualifiedUseAfter2008 : Bool
  noSubsidyIfStatementRequired : Bool
  timelyReceived : Bool
  knowsAnyAssuranceIncorrect : Bool
  statesMarried : Bool
  deriving Repr, ToJson, FromJson

def reliable (a : Assurance) :=
  a.acceptableFormatSignedUnderPerjury && a.principalResidence && a.full121Exclusion &&
  a.noNonqualifiedUseAfter2008 && a.noSubsidyIfStatementRequired && a.timelyReceived &&
  !a.knowsAnyAssuranceIncorrect

structure DispositionRecord where
  otherwiseCovered : Bool
  residence : Bool
  priceOfEntireResidenceCents : Nat
  agents : Participants
  seller : Option Assurance
  holidaysAtFilingPlace : List Date
  deriving Repr, ToJson, FromJson

def exceptedSale (q : DispositionRecord) :=
  q.residence && q.seller.any fun s =>
    -- Round UP for this upper-bound comparison so that one cent over fails.
    exemptClosing ((q.priceOfEntireResidenceCents+99)/100) (reliable s) s.statesMarried

inductive Reporting where
 | outside
 | retainCertificationThrough (year : Nat)
 | form1099S (person : Responsible) (statementDue : Date)
    (separateComplianceChargeForbidden checkResidenceFields : Bool)
 deriving Repr, ToJson, DecidableEq

def saleReporting (k : String) (q : DispositionRecord) : Option (Resolution Reporting) := do
  guard (k=="US:6045")
  if !q.otherwiseCovered then return .onlyWhen false .outside .outside
  let agent ← reporter q.agents
  let deadline ← Returns.following ⟨2026,2,15⟩ (⟨2026,2,16⟩ :: q.holidaysAtFilingPlace)
  return ⟨true,exceptedSale q,.outside,.form1099S agent deadline true q.residence,
                                      .retainCertificationThrough 2029⟩

theorem mortgage_precedence (q : Participants)
    (noOverride : q.validWrittenDesignation=none) (noClosing : !q.hasCloser)
    (lender : q.mortgageLender) : reporter q = some .mortgageLender := by
  simp_all [reporter,defaultReporter]

theorem price_of_whole_residence (c : Nat) (a : Assurance) :
    exemptClosing ((c+99)/100) (reliable a) a.statesMarried ↔
       reliable a ∧ c ≤ (if a.statesMarried then 50000000 else 25000000) := by
  unfold exemptClosing; cases a.statesMarried <;> simp <;> omega

def plainCertificate (price : Nat) : DispositionRecord :=
  ⟨true,true,price,⟨none,false,true,true,true,false⟩,
    some ⟨true,true,true,true,true,true,false,false⟩,[]⟩

set_option maxRecDepth 12000 in
theorem threshold_for_one_owner :
  resolve (saleReporting "US:6045") (plainCertificate 25000000)=
     some (.retainCertificationThrough 2029) ∧
  resolve (saleReporting "US:6045") (plainCertificate 25000001)=
     some (.form1099S .mortgageLender ⟨2026,2,17⟩ true true) := by decide +kernel

theorem who_reports_a_sale (k : String) (x : DispositionRecord) (v : Reporting) :
    resolve (saleReporting k) x=some v ↔ permits (saleReporting k) x v :=
  prescribed_effect (saleReporting k) x v
end TaxLaw.RealEstateLaw
