import TaxLaw.CheckCorporateDealerReturn
import TaxLaw.CheckCorporateTransport

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck
open Transport (Transaction Asset)
open California (Date)
open Registration (Chapter Purchaser Destination)
open RetailTransactionsLaw (TaxableUse)

structure FirstDue where
  purchaserPaysAt : Date
  delinquency6292 : Bool
  delinquency6293 : Bool
  delinquencyAsIf6451 : Bool
  deriving Repr, ToJson, DecidableEq

def firstDue (t : TaxableUse) : Option (Option FirstDue) :=
  if !(t.firstCoveredUseInCalifornia.all Date.valid) then none else
  if !Transport.listed t.property then some none else
    some (t.firstCoveredUseInCalifornia.map (fun d =>
      ⟨d,Transport.registered t.property,Transport.identified t.property || Transport.trailer t.property,
        Transport.craft t.property⟩))

def FirstTaxable (t : TaxableUse) : Option FirstDue → Prop
  | none => t.firstCoveredUseInCalifornia.all Date.valid ∧
      (t.firstCoveredUseInCalifornia = none ∨ ¬Transport.listed t.property)
  | some due => t.firstCoveredUseInCalifornia = some due.purchaserPaysAt ∧ due.purchaserPaysAt.valid ∧
      Transport.listed t.property ∧
      (due.delinquency6292 ↔ Transport.registered t.property) ∧
      (due.delinquency6293 ↔ Transport.trailer t.property ∨ Transport.identified t.property) ∧
      (due.delinquencyAsIf6451 ↔ Transport.craft t.property)

theorem first_event_and_each_deadline (t : TaxableUse) (v : Option FirstDue) :
    firstDue t = some v ↔ FirstTaxable t v := by
  cases v with
  | none => cases h : t.firstCoveredUseInCalifornia <;> simp [firstDue,FirstTaxable,h] <;> grind
  | some v =>
    rcases v with ⟨d,a,b,c⟩
    cases h : t.firstCoveredUseInCalifornia <;> simp [firstDue,FirstTaxable,h] <;> grind

def dueAtUse := established "First taxable event date" first_event_and_each_deadline
  ⟨.vessel true,some ⟨2025,11,12⟩⟩

structure BuyerFiling where
  sale : Transaction
  useTaxDueCents : Nat
  submittedToResponsibleAgency : Option Date
  overdueRegistrationIdentificationOrTransferPenalty : Bool
  untimely6455 : Bool
  unpaidWhenRequiredCents : Nat
  deriving Repr, ToJson, FromJson

def buyerForm (f : BuyerFiling) : Registration.Application :=
  ⟨f.submittedToResponsibleAgency.map Date.stamp,f.overdueRegistrationIdentificationOrTransferPenalty,
    f.unpaidWhenRequiredCents,f.untimely6455⟩

structure DirectPayment where
  taxCents : Nat
  filing : Purchaser
  deriving Repr, ToJson, DecidableEq

def DirectAccount (t : Transaction) (c : Chapter) :=
  t.retail ∧ match c with
    | .registered => Transport.registered t.asset ∧ ¬(Transport.license t ∨ t.lease)
    | .identified => (Transport.trailer t.asset ∨ Transport.identified t.asset) ∧
        ¬(Transport.license t ∨ t.lease ∨ t.sellerPermitRequiredForThisKind)
    | .undocumented => ¬t.holderRegularlySellingVessels ∧ t.asset = .vessel true

theorem buyer_instead_of_seller (t : Transaction) (c : Chapter) :
    Registration.trigger t c ↔ DirectAccount t c := by
  cases c <;> simp [DirectAccount,Registration.trigger] <;> grind

def buyerGap := "Application date or unpaid use tax at the due date"
def validBuyer (x : BuyerFiling) :=
  x.submittedToResponsibleAgency.all Date.valid && x.unpaidWhenRequiredCents ≤ x.useTaxDueCents

def directOffice (c : Chapter) (x : BuyerFiling) : Outcome DirectPayment :=
  if Registration.trigger x.sale c then
    requireFacts (validBuyer x) buyerGap
      (.ordinary ⟨x.useTaxDueCents,Registration.payable (x.sale,buyerForm x)⟩)
  else .outside

def AtOffice (x : BuyerFiling) (v : DirectPayment) :=
  v.taxCents = x.useTaxDueCents ∧
   v.filing.purchaserPays = (if x.sale.asset ∈ [Asset.home,.coach] then Destination.housing else .motorVehicles) ∧
   ¬v.filing.retailerMayCollect ∧
   (v.filing.relievedOf6452 ↔ ∃ d, x.submittedToResponsibleAgency = some d) ∧
   DefaultsFor (buyerForm x) v.filing.consequences

def BuyerPayer (c : Chapter) (x : BuyerFiling) : Outcome DirectPayment → Prop
  | .outside => ¬DirectAccount x.sale c
  | .needs information => DirectAccount x.sale c ∧ ¬ validBuyer x ∧ information = buyerGap
  | .ordinary v => DirectAccount x.sale c ∧ validBuyer x ∧ AtOffice x v
  | .special _ => False

theorem office_and_defaults (c : Chapter) (x : BuyerFiling) (y : Outcome DirectPayment) :
    directOffice c x = y ↔ BuyerPayer c x y := by
  have office (p : Asset) :
      Registration.office p = (if p ∈ [Asset.home,.coach] then Destination.housing else .motorVehicles) := by
    cases p <;> simp [Registration.office]
  have duty (v : DirectPayment) :
      DirectPayment.mk x.useTaxDueCents (Registration.payable (x.sale,buyerForm x)) = v ↔ AtOffice x v := by
    rcases v with ⟨n,loc,m,ret,d⟩
    simp only [AtOffice,←office]
    simp [Registration.payable,←independent_application_and_tax_defaults]
    cases h : x.submittedToResponsibleAgency <;> simp [buyerForm,h] <;> grind
  cases y <;>
    simp [directOffice,requireFacts,BuyerPayer,←buyer_instead_of_seller,←duty] <;> grind

def exampleBuyer (a : Asset) : BuyerFiling :=
  ⟨{RetailTransactionsLaw.privateVehicle with asset := a},90000,some ⟨2025,3,12⟩,true,false,0⟩

def buyerOfficeRule (c : Chapter) (a : Asset) :=
  rule (BuyerPayer c) (directOffice c) (office_and_defaults c) (exampleBuyer a)

def homeOrRoad := buyerOfficeRule .registered .home
def ohvOrPTI := buyerOfficeRule .identified (.vehicle false false true)
def unrecordedVessel := buyerOfficeRule .undocumented (.vessel true)

theorem purchaser_application_alone_relieves_6452 :
    directOffice .registered (exampleBuyer .home) =
      .ordinary ⟨90000,⟨.housing,false,true,⟨true,0⟩⟩⟩ ∧
    directOffice .undocumented
        {(exampleBuyer (.vessel true)) with submittedToResponsibleAgency := none,unpaidWhenRequiredCents := 87} =
      .ordinary ⟨90000,⟨.motorVehicles,false,false,⟨false,87⟩⟩⟩ := by decide +kernel

end TaxLaw.CheckCorporate
