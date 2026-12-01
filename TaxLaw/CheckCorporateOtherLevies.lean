import TaxLaw.CheckCorporateChapterOffset

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

def taxpayerTwo (x : CaliforniaYear) :=
  measuredFranchise x || coveredExit x || (exposed x.minimum && !shortDormant x.minimum.contact)

def TaxpayerTwo (x : CaliforniaYear) :=
  UnderTwo x ∨ Dissolution x ∨ (Exposure x.minimum ∧ ¬Dormant x.minimum.contact)

theorem franchise_taxpayer (x : CaliforniaYear) : taxpayerTwo x ↔ TaxpayerTwo x := by
  simp [taxpayerTwo,TaxpayerTwo, ← (change_year x).1, ←exit_charge, ←state_link,
    ←no_business_for_fifteen_days,or_assoc]

structure LocalTax where
  year : CaliforniaYear
  stateCountyOrCityTaxOrLicense : Bool
  otherImpost : Franchise.Charge
  deriving Repr, ToJson, FromJson

def displaced (x : LocalTax) :=
  x.stateCountyOrCityTaxOrLicense && (taxpayerTwo x.year || measuredIncome x.year) &&
   sector x.year.industry != .corporation && !Franchise.remains x.otherImpost

def Substitution (x : LocalTax) :=
  (BusinessSector x.year.industry .bank ∨ BusinessSector x.year.industry .financial) ∧
  (TaxpayerTwo x.year ∨ UnderThree x.year) ∧ x.stateCountyOrCityTaxOrLicense ∧
    ¬EnterpriseLaw.Retained x.otherImpost

theorem levy_list (x : LocalTax) : displaced x ↔ Substitution x := by
  simp only [Substitution, displaced, ← leasing_exception, ← (change_year x.year).2,
    ←franchise_taxpayer, ← EnterpriseLaw.enumerated]
  cases sector x.year.industry <;> simp <;> grind

def localTax (x : LocalTax) :=
  requireFacts (taxRecords x.year) chapterGaps (exception (displaced x))

def LawBankLevy (x : LocalTax) (r : Outcome Bool) :=
  Supported (taxRecords x.year) chapterGaps (Exception (Substitution x) r) r

theorem bank_in_lieu (x : LocalTax) (r : Outcome Bool) :
    localTax x = r ↔ LawBankLevy x r :=
  supported Iff.rfl (exceptions (levy_list x) r)

def bankInLieu := rule LawBankLevy localTax bank_in_lieu ⟨activeCalifornia bank,true,.salesOrUse⟩

structure Assessment where
  year : CaliforniaYear
  subject : Franchise.Charge
  specialFranchiseOwnedHeldOrUsed : Bool
  realPropertyOtherwiseExempt : Bool
  productiveActualRealtyAloneCents : Nat
  intangibleRightsValueCents : Nat
  deriving Repr, ToJson, FromJson

def assets (x : Assessment) (subjectToTwo : Bool) : EnterpriseLaw.FranchiseAsset :=
  ⟨subjectToTwo,x.subject,x.specialFranchiseOwnedHeldOrUsed,x.realPropertyOtherwiseExempt,
   x.productiveActualRealtyAloneCents,x.intangibleRightsValueCents⟩

def assessProperty (x : Assessment) :=
  requireFacts (taxRecords x.year) chapterGaps <|
    finding chapterGaps (some (EnterpriseLaw.substitution (assets x (taxpayerTwo x.year))))

def LocalProperty (x : Assessment) (r : EnterpriseLaw.Interest) :=
  ∃ subject : Bool, (subject ↔ TaxpayerTwo x.year) ∧ EnterpriseLaw.AssetsCharged (assets x subject) r

def LawProperty (x : Assessment) (y : Outcome EnterpriseLaw.Interest) :=
  Supported (taxRecords x.year) chapterGaps (Finding chapterGaps (LocalProperty x) y) y

theorem actual_real_interest (x : Assessment) (y : Outcome EnterpriseLaw.Interest) :
    assessProperty x = y ↔ LawProperty x y := by
  apply supported Iff.rfl
  apply found
  intro r
  simp [LocalProperty,←franchise_taxpayer,←EnterpriseLaw.interest_retained]

def propertyRule := rule LawProperty assessProperty actual_real_interest
  ⟨activeCalifornia nonfinancial,.specialFranchiseRealty,true,false,3200000,800000⟩

structure LocalCollection where
  year : CaliforniaYear
  askedOfficer : Bool
  stateLocalCollectorReceivedRealOrPersonalPropertyTax : Bool
  firstDayOfTaxYearOnRoll : California.Date
  receipt : EnterpriseLaw.Receipt
  deriving Repr, ToJson, FromJson

def receiptOwed (x : LocalCollection) :=
  taxpayerTwo x.year && x.askedOfficer && x.stateLocalCollectorReceivedRealOrPersonalPropertyTax

def FurnishReceipt (x : LocalCollection) :=
  x.askedOfficer ∧ TaxpayerTwo x.year ∧ x.stateLocalCollectorReceivedRealOrPersonalPropertyTax

def receiptContents (x : LocalCollection) :=
  let r := x.receipt
  !r.description.isEmpty && r.rateDenominator > 0 && (Dates.mk r.first r.last).ordered &&
    r.first == x.firstDayOfTaxYearOnRoll && California.Statute.tomorrow r.last == Procedure.months r.first 12

def collectionGap := "Official property description, assessed value, rate, amount and covered dates"
def runReceipt (x : LocalCollection) :=
  requireFacts (taxRecords x.year) chapterGaps <|
    if receiptOwed x then requireFacts (receiptContents x) collectionGap (.ordinary x.receipt)
    else .outside

def LawReceipt (x : LocalCollection) (y : Outcome EnterpriseLaw.Receipt) :=
  Supported (taxRecords x.year) chapterGaps
    ((¬FurnishReceipt x ∧ y = .outside) ∨ (FurnishReceipt x ∧
      Supported (receiptContents x) collectionGap (y = .ordinary x.receipt) y)) y

theorem request_and_payment (x : LocalCollection) (y : Outcome EnterpriseLaw.Receipt) :
    runReceipt x = y ↔ LawReceipt x y := by
  have yes : receiptOwed x ↔ FurnishReceipt x := by
    simp [receiptOwed,FurnishReceipt,franchise_taxpayer]
    grind
  apply supported Iff.rfl
  simp only [←yes, Supported, requireFacts]
  cases receiptOwed x <;> cases receiptContents x <;> simp [eq_comm]

def paidLocal : LocalCollection :=
  ⟨activeCalifornia bank,true,true,⟨2025,7,1⟩,⟨"Lot",8500000,1,100,85000,⟨2025,7,1⟩,⟨2026,6,30⟩⟩⟩

def propertyReceipt := rule LawReceipt runReceipt request_and_payment paidLocal

theorem whole_year_of_assessment :
    runReceipt paidLocal = .ordinary paidLocal.receipt ∧
    runReceipt {paidLocal with receipt := {paidLocal.receipt with last := ⟨2025,7,2⟩}} =
      .needs collectionGap := by decide +kernel
end TaxLaw.CheckCorporate
