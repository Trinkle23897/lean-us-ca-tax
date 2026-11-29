import TaxLaw.TaxAdministration
namespace TaxLaw.Examination
open SourceReading Procedure Merchants Lean
/-- Dollars except for fields denoted Units, which are ten-thousandths of a dollar.
    One year-round interest-free demand gift loan between individuals.
    The lender has no other loans to the borrower, the borrower has no
    other gift loans and spouse aggregation is reflected in both tests. -/
structure FamilyLoan where
  principal : Nat
  purchaseOrCarryIncomeProducingAssets : Bool
  borrower163dNetIncomeIncludingDeferredInterest : Int
  qualifyingUnchangedFullYearSingleLoanWithNoInterestVerified : Bool
  neitherAvoidanceNorOtherExceptionBothVersionsSameIncomeAndPrincipal : Bool
  deriving Repr,ToJson,FromJson
def year2025BP := 422
def smallGift (x : FamilyLoan) :=
  x.principal ≤ 10000 && !x.purchaseOrCarryIncomeProducingAssets
def freeAmount (x : FamilyLoan) := if smallGift x then 0 else year2025BP*x.principal
def capacity (nii : Int) := if nii ≤ 1000 then 0 else nii.toNat
def incomeUnits (x : FamilyLoan) :=
  let gross := freeAmount x
  if x.principal ≤ 100000 then min gross (capacity x.borrower163dNetIncomeIncludingDeferredInterest*10000)
    else gross
theorem small_net_zero (x : FamilyLoan) (a : x.principal ≤ 100000)
    (h : x.borrower163dNetIncomeIncludingDeferredInterest ≤ 1000) :
    incomeUnits x=0 := by simp [incomeUnits,capacity,h,a]
theorem large_debt_unlimited (x : FamilyLoan) (a : 100000 < x.principal) :
    incomeUnits x=422*x.principal := by
  have b : ¬x.principal ≤ 10000 := by omega
  simp [incomeUnits,freeAmount,smallGift,Nat.not_le.mpr a,b,year2025BP]
theorem imputation_bound (x : FamilyLoan) : incomeUnits x ≤ freeAmount x := by
  unfold incomeUnits
  simp only
  split <;> omega
def verified (x : FamilyLoan) :=
  x.principal>0 && x.qualifyingUnchangedFullYearSingleLoanWithNoInterestVerified &&
   x.neitherAvoidanceNorOtherExceptionBothVersionsSameIncomeAndPrincipal
def impute : Article "US:7872" :=
 ⟨checked verified smallGift (fun x => (freeAmount x, incomeUnits x)) (fun _ => (0,0))
    (fun x => (freeAmount x,incomeUnits x))
    (by
       intro x _
       cases h : smallGift x <;> simp [incomeUnits,freeAmount,h])⟩
structure Lender where
  taxpayer : Personal.Input
  loan : FamilyLoan
  soleTaxableInterestResidentCashBasisNoOtherAdjustmentsConfirmed : Bool
  deriving ToJson,FromJson,Repr
def recognize (x : Lender) :=
 let base := x.taxpayer.base
 let h := {base.household with taxableInterest := Int.ofNat (rounded (incomeUnits x.loan) 10000)}
 {x.taxpayer with base := {base with household := h}}
theorem recognize_interest (x : Lender) :
    (recognize x).base.household.taxableInterest = ↑(rounded (incomeUnits x.loan) 10000) ∧
    (recognize x).base.california = x.taxpayer.base.california := ⟨rfl,rfl⟩
structure ImputedReturn where
  marketBP : Nat
  deMinimis : Bool
  forgoneTransferUnits : Nat
  incomeTaxRetransferUnits : Nat
  taxableInterest : Int
  personal : Personal.Output
  deriving ToJson,Repr
def familyReturn (x : Lender) : Except String ImputedReturn := do
  let t := x.taxpayer
  let f := x.loan
  if !verified f || !x.soleTaxableInterestResidentCashBasisNoOtherAdjustmentsConfirmed ||
     t.base.household.taxableInterest != 0 || t.base.california.residence.source?.isSome ||
     t.investment.isSome || t.investmentLoan?.isSome || t.child.isSome ||
     !t.parent.isEmpty || Personal.has2555 t then
    throw "2025 resident lender only. Verify blended rate, direct gift demand loan, spouse aggregation, section 163(d) income and both laws."
  let next := recognize x
  let v ← Personal.calculate next
  return ⟨year2025BP,smallGift f,freeAmount f,incomeUnits f,next.base.household.taxableInterest,v⟩
def giftLoan (principal : Nat) (income : Int) (producing : Bool := false) : Lender :=
    ⟨Cases.baseline,⟨principal,producing,income,true,true⟩,true⟩
end TaxLaw.Examination
