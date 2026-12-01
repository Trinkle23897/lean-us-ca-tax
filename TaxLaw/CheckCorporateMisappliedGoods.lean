import TaxLaw.CheckCorporateRetailTransaction
import TaxLaw.WhereVehicleTaxIsDue
import TaxLaw.CheckCorporateRetailFindings

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

/-- Section 6421(b) removes just the exclusion in §6009.1. -/
structure CertifiedUse where
  atPurchase : Exchange
  writtenCertificateOfChapterExemptUse : Bool
  sellerTookInGoodFaith : Bool
  differentFromCertifiedMannerOrPurpose : Bool
  dayOfUse : California.Date
  costToBuyer : Nat
  deriving Repr, ToJson, FromJson

def inconsistentUse (x : CertifiedUse) :=
  let e := x.atPurchase
  let a := e.activity
  x.differentFromCertifiedMannerOrPurpose && tpp e.property &&
    (GoodsLaw.enhanced true (factsFor true e) ||
     (!a.actualSaleInRegularCourse && (a.ownerActsOnRightHere || a.lesseeHasPossessionOrExercisesRightHere)))

def OtherPurpose (x : CertifiedUse) :=
  let a := x.atPurchase.activity
  Physical x.atPurchase.property ∧ x.differentFromCertifiedMannerOrPurpose ∧
   (((a.ownerActsOnRightHere ∨ a.lesseeHasPossessionOrExercisesRightHere) ∧ ¬a.actualSaleInRegularCourse) ∨
    Counterfeit true x.atPurchase)

theorem use_including_export (x : CertifiedUse) : inconsistentUse x ↔ OtherPurpose x := by
  simp [inconsistentUse,OtherPurpose,fixtures_and_lines,GoodsLaw.same_day_or_later,labelled_purchase_or_sale]
  grind

structure CertifiedLiability where
  sellerRelieved : Bool
  buyerSaleDateAndGrossReceipts : Option (Nat × Nat)
  deriving Repr, ToJson, DecidableEq

def buyerCharged (x : CertifiedUse) : CertifiedLiability :=
  ⟨x.sellerTookInGoodFaith,if inconsistentUse x then some (x.dayOfUse.stamp,x.costToBuyer) else none⟩

def CertifiedAccounts (x : CertifiedUse) (v : CertifiedLiability) :=
  v.sellerRelieved = x.sellerTookInGoodFaith ∧
   ((OtherPurpose x ∧ v.buyerSaleDateAndGrossReceipts = some (x.dayOfUse.stamp,x.costToBuyer)) ∨
   (¬ OtherPurpose x ∧ v.buyerSaleDateAndGrossReceipts = none))

def certifiedDates (x : CertifiedUse) :=
  !x.writtenCertificateOfChapterExemptUse || (tradeDates x.atPurchase &&
   (!inconsistentUse x || (x.dayOfUse.valid && x.atPurchase.day.stamp ≤ x.dayOfUse.stamp)))

def certificateDayGap := "交易、判决和改用途的有效日期及先后顺序"

def certificationBill (x : CertifiedUse) :=
  requireFacts (certifiedDates x) certificateDayGap
    (assess x.writtenCertificateOfChapterExemptUse (inconsistentUse x) (buyerCharged x))

def CertificateLiability (x : CertifiedUse) (y : Outcome CertifiedLiability) :=
  Supported (certifiedDates x) certificateDayGap
    (Determination x.writtenCertificateOfChapterExemptUse (OtherPurpose x) (CertifiedAccounts x) y) y

theorem deemed_retail_sale (x : CertifiedUse) (y : Outcome CertifiedLiability) :
    certificationBill x = y ↔ CertificateLiability x y := by
  apply supported Iff.rfl
  apply determines Iff.rfl (use_including_export x)
  intro v
  cases v
  simp [CertifiedAccounts, buyerCharged, ←use_including_export]
  grind

def changedCertificate := rule CertificateLiability certificationBill deemed_retail_sale
  ⟨bookstore,true,true,true,⟨2025,3,17⟩,3200⟩

open RetailTransactionsLaw

inductive ClearanceStatement where
  | noTaxDueOrExpected | taxPaid | arrangementsAllowRegistration | noStatement
  deriving Repr, DecidableEq, ToJson, FromJson

structure TitleCertificate where
  facts : Clearance
  boardFinding : ClearanceStatement
  deriving Repr, ToJson, FromJson

structure RegistrationPermission where
  boardMayProvideCertificates : Bool
  agency : Option Registration.Destination
  findingPermittedOnCertificate : ClearanceStatement
  misdemeanor : Bool
  deriving Repr, DecidableEq, ToJson

def completion (x : TitleCertificate) : RegistrationPermission :=
  let r := clearTitle x.facts
  ⟨x.facts.property != .other,r.1,if r.1.isSome then x.boardFinding else .noStatement,r.2⟩

def TitleDirections (x : TitleCertificate) (v : RegistrationPermission) :=
  let f := x.facts
  (v.boardMayProvideCertificates ↔ f.property ≠ .other) ∧
  (v.misdemeanor ↔ f.issuedAlteredForgedOrUsedContraryToRequirements ∧ f.property ≠ .other) ∧
  v.agency = (if f.properFormAndAllBoardConditions ∧ f.fromBoardOrRetailerOfListedItems ∧
           f.boardProvidesForIssuance then clearanceOffice f.property else none) ∧
  v.findingPermittedOnCertificate = (if v.agency = none then .noStatement else x.boardFinding)

theorem registration_by_office (x : TitleCertificate) (v : RegistrationPermission) :
    some (completion x) = some v ↔ TitleDirections x v := by
  have h := (clearance_and_offense x.facts (clearTitle x.facts)).mp rfl
  cases v
  cases hc : (clearTitle x.facts).1 <;> simp [completion,TitleDirections,hc] at * <;> grind

def titleRegistration := established "登记证明" registration_by_office
  ⟨⟨.mobile18008,true,true,true,false⟩,.arrangementsAllowRegistration⟩
end TaxLaw.CheckCorporate
