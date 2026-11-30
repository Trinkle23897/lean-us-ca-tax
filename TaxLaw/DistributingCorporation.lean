import TaxLaw.EarningsCorrections

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (clause)

-- One distribution after the year-end E&P entries. Use the same
-- property as for §311 but independently compute the §312 basis.
-- Include any taxes on the gain in the amounts before distribution.
structure ProfitsReturn where
  year : EarningsYear
  opening : Int
  property : PropertyPayout
  earningsBasis : Nat
  noGainUnderNonrecognitionRule : Bool := false
  excludedStock305a : Bool := false
  allocation355or356 : Option Int := none
  allocation368CorD : Option Int := none
  usMadeGuaranteedInsuredOrCommittedLoan : Nat := 0
  collateralBasisIgnoring1016a2 : Nat := 0
  paidInCapitalTerminatedInTitle11 : Option Nat := none
  redemptionCap302aOr303 : Option Nat := none
  valuationsTimingAndAllocationVerified : Bool
  deriving Repr, FromJson, ToJson
-- Reg. §1.312-1(d) charges the value of the taxable portion of the
-- issuer's own shares or rights to E&P, with no §312(b) appreciation.
-- Submit that portion separately from property with an adjusted basis.
def epAsset (y : ProfitsReturn) :=
  let a := y.property.assets
  {a with assetBasis := if y.property.ownStockOrRights then a.distributedFMV else y.earningsBasis}
def recognizedPayout (y : ProfitsReturn) :=
  y.property.withRespectToStock && !y.noGainUnderNonrecognitionRule && !y.excludedStock305a
def bridgeLoan (y : ProfitsReturn) :=
  if recognizedPayout y then y.usMadeGuaranteedInsuredOrCommittedLoan-y.collateralBasisIgnoring1016a2 else 0
def allocatedChange (y : ProfitsReturn) :=
  y.allocation355or356.getD 0 + y.allocation368CorD.getD 0
def deficitRelief (y : ProfitsReturn) :=
  min (-y.opening).toNat (y.paidInCapitalTerminatedInTitle11.getD 0)
def openingAfterAllocations (y : ProfitsReturn) := y.opening + deficitRelief y + allocatedChange y
def returnValid (y : ProfitsReturn) :=
  y.valuationsTimingAndAllocationVerified && validEarningsYear y.year &&
    !y.property.completeLiquidation &&
    y.property.assets.liabilityOnOtherProperty+y.property.assets.otherLiabilityAssumed ≤
      y.property.assets.distributedFMV
def earnings312 (y : ProfitsReturn) (state : Bool) : Payout.Earnings :=
  let now := earningsBeforePayout y.year state
  let opening := openingAfterAllocations y
  if !recognizedPayout y then ⟨0,now,Payout.pool opening now,0,opening+now⟩
  else
    let raw := Payout.adjust (epAsset y) opening (now+bridgeLoan y)
    let used := min raw.reduction (y.redemptionCap302aOr303.getD raw.reduction)
    ⟨raw.appreciation,now+raw.appreciation,raw.available,used,opening+now+raw.appreciation-used⟩
theorem loan_reverses_after_distribution (y : ProfitsReturn) (state : Bool) :
    let v := earnings312 y state
    v.nextYear + v.reduction = openingAfterAllocations y + v.current ∧ v.reduction ≤ v.available := by
  have h := Payout.available_cap (epAsset y) (openingAfterAllocations y)
    (earningsBeforePayout y.year state + bridgeLoan y)
  simp only [earnings312]
  split <;> simp only <;> omega

def singlePayout : ProfitsReturn :=
  let mine : DrillingOrMine := ⟨true,false,1200,12*2025,some (12*2025+6)⟩
  let year : EarningsYear :=
    {opens := ⟨2025,1,1⟩, monthCount := 12, grossEverywhere := 800, grossUSA := 800,
     beforeTheseEntries := 185,expenses179 := [⟨125,0,false,true⟩],mines := [mine]}
  let property : PropertyPayout := ⟨true,false,false,true,⟨300,400,200,0,0,0,0⟩,false,0⟩
  {year, opening := 50, property, earningsBasis := 300, usMadeGuaranteedInsuredOrCommittedLoan := 400,
   collateralBasisIgnoring1016a2 := 250, valuationsTimingAndAllocationVerified := true}
theorem distribution_two_bases :
    returnValid singlePayout ∧ gain311 singlePayout.property = 200 ∧
    earnings312 singlePayout false = ⟨100,200,400,400,-150⟩ ∧
    earnings312 {singlePayout with redemptionCap302aOr303 := some 75} false =
      ⟨100,200,400,75,175⟩ := by decide +kernel

def ownShares : ProfitsReturn :=
  {singlePayout with
   opening := 900, earningsBasis := 0, usMadeGuaranteedInsuredOrCommittedLoan := 0,
   property := ⟨true,false,true,false,⟨0,1000,0,0,0,0,0⟩,false,0⟩}
theorem own_shares_only_charge :
    gain311 ownShares.property = 0 ∧ earnings312 ownShares false = ⟨0,100,1000,1000,0⟩ ∧
    earnings312 {ownShares with excludedStock305a := true} false = ⟨0,100,1000,0,1000⟩ := by decide +kernel

def distributionEntries (y : ProfitsReturn) : List Finding :=
  let ok := returnValid y
  let paid := ok && recognizedPayout y
  let prop := epAsset y
  let s := y.year.sale
  let a := earnings312 y false
  let historic := change1913 s
  let amount := amountIf paid
  let rise := paid && a.appreciation > 0
  let nontax := ok && !recognizedPayout y
  let loan := paid && bridgeLoan y > 0
  let transfer := fun (v : Option Int) => balanceIf (ok && v.isSome) (v.getD 0)
  [[clause paid False (.dollars a.reduction),clause ok False (.signedDollars a.nextYear),
    clause (¬ok) False (.review "Verify bases, E&P asset and liabilities, prior earnings, tax accrual, reorganization allocations and timing.")],
   amount prop.cash, amount prop.ownPrincipalOrOIDPrice, amount prop.assetBasis,
   amountIf rise prop.distributedFMV, amountIf rise a.appreciation, amountIf rise prop.distributedFMV,
   amountIf (paid && !y.property.ownStockOrRights) y.earningsBasis,
   amount (prop.liabilityOnOtherProperty+prop.otherLiabilityAssumed),
   amount prop.liabilityOnOtherProperty, amount prop.otherLiabilityAssumed,
   amountIf nontax 0, amountIf (ok && y.noGainUnderNonrecognitionRule) 0,
   amountIf (ok && y.excludedStock305a) 0,
   instructionIf ok "Include rights to acquire stock or securities.",
   instructionIf false "Former subsection (e).",
   balanceIf ok historic.1, amountIf ok s.adjustedWithout1913, amountIf ok s.adjustedForGain,
   [clause ok False (.signedDollars (recognizedOnBasis s s.adjustedForGain)),
    clause ok False (.dollars s.disallowedWash1091)],
   amountIf ok (nondividendExclusion y.year), amountIf ok y.year.receivedBasisReturn,
   amountIf ok y.year.receivedStockWithBasisAllocationOr307b,
   amountIf (ok && recognizedOnBasis s s.adjustedForGain ≥ 0) historic.2,
   [clause (ok ∧ recognizedOnBasis s s.adjustedForGain < 0) False (.signedDollars historic.1),
    clause (ok ∧ recognizedOnBasis s s.adjustedForGain < 0) False (.dollars historic.2)],
   transfer y.allocation355or356, transfer y.allocation368CorD,
   instructionIf loan "Apply the temporary loan adjustment at distribution.",
   amountIf loan y.usMadeGuaranteedInsuredOrCommittedLoan,
   amountIf loan y.collateralBasisIgnoring1016a2,
   [clause loan False (.dollars (bridgeLoan y)), clause loan False (.signedDollars (-(bridgeLoan y : Int)))],
   instructionIf false "Former subsection (j)."]

def depreciationAndDebtEntries (t : ProfitsReturn) : List Finding :=
  let y := t.year
  let ok := returnValid t
  let recovered := fun k =>
    ((y.depreciation.filter (fun a => a.kind == k)).map (appropriateRecovery (minorUSSource y))).sum
  let reit := ((y.expenses179.filter (except179D false y.reit)).map (expensedYear false y.reit)).sum
  let terminated := ok && t.paidInCapitalTerminatedInTitle11.isSome
  [amountIf (ok && !minorUSSource y) (recovered .straight),
   amountIf ok (recovered .unitOrReasonableNotYears), amountIf ok (recovered .tangible168),
   amountIf ok (recovered179 y false-reit),amountIf (ok && y.reit) reit,
   amountIf (ok && minorUSSource y) (recovered .straight), amountIf ok (recoveredAsset y),
   amountIf ok (y.debtCancellation-y.dischargeApplied1017),
   instructionIf (terminated && t.opening < 0) "Reduce the deficit for an extinguished ownership interest.",
   amountIf terminated (t.paidInCapitalTerminatedInTitle11.getD 0),
   amountIf (terminated && t.opening < 0) (-t.opening).toNat, amountIf terminated (deficitRelief t),
   amountIf ok (allowedDebtInterest y)]
end TaxLaw.CorporateEarningsLaw
