import TaxLaw.ExemptionComponents
import TaxLaw.CapitalizeOrDeduct
import TaxLaw.CorporateDividends

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

structure MatchedShort where
  paymentInPlaceOfDividend : Nat := 0
  shortSaleProceeds : Nat := 0
  preferred : Bool := false
  peak85WithThis : Nat := 0
  peak365WithThis : Nat := 0
  daysToClose : Nat := 0
  yearSpan : Nat := 365
  identicalOrRightDays : Nat := 0
  riskDiminishedAdditionalDays : Nat := 0
  ordinaryIncomeForCollateral : Nat := 0
  basisOfCoverStock : Nat := 0
  straddle1092 : Bool := false
  hedge1256e : Bool := false
  obligation1277or1282 : Bool := false
  carryingInterestAfterOtherLimits : Nat := 0
  otherCarryingCosts : Nat := 0
  interestAndOID : Nat := 0
  ordinaryIncome1271etc : Nat := 0
  dividends : Nat := 0
  drd : Nat := 0
  paymentsFromSecurityLoan : Nat := 0
  deriving Repr, ToJson, FromJson

namespace MatchedShort
def unusual (p : MatchedShort) :=
  p.paymentInPlaceOfDividend>0 &&
   Disposition.exceptionalSize p.preferred p.shortSaleProceeds p.shortSaleProceeds
     (max p.paymentInPlaceOfDividend p.peak85WithThis) (max p.paymentInPlaceOfDividend p.peak365WithThis)

def days (p : MatchedShort) :=
  p.daysToClose-p.identicalOrRightDays-p.riskDiminishedAdditionalDays

def soon (p : MatchedShort) := decide (p.days≤(if p.unusual then p.yearSpan else 45))

def addH (p : MatchedShort) :=
  if p.soon then p.paymentInPlaceOfDividend-(if p.unusual then 0 else p.ordinaryIncomeForCollateral)
  else 0

def remainingCosts (p : MatchedShort) :=
  p.carryingInterestAfterOtherLimits+p.otherCarryingCosts+(p.paymentInPlaceOfDividend-p.addH)
def yieldG (p : MatchedShort) :=
  p.interestAndOID+p.ordinaryIncome1271etc+(p.dividends-p.drd)+p.paymentsFromSecurityLoan
def addG (p : MatchedShort) :=
  if p.straddle1092 && !p.hedge1256e then p.remainingCosts-p.yieldG else 0
end MatchedShort

structure CapitalPlan where
  outlay : Overhead.CapitalOutlay
  energySectionSuffix : String := ""
  drilling : Bool := false
  foreignWell : Bool := false
  nonproductive : Bool := false
  deductible59eOr291 : Bool := false
  electDrilling : Bool := false
  yearsSincePaid : Nat := 0
  electedDomesticRehabNonLocomotive : Bool := false
  rollingStockBasis : Nat := 0
  maximum12MonthCost : Nat := 0
  replacementTieMethod : Bool := false
  position : MatchedShort := {}
  deriving Repr, ToJson, FromJson

def cost263 (p : CapitalPlan) : List EstimateLine :=
  let x := p.outlay
  let money := fun k => baseLine (x.newBuildingOrPermanentImprovement && x.separatelyAuthorized==k) x.amount
  let energy := fun k => baseLine (x.newBuildingOrPermanentImprovement &&
     x.separatelyAuthorized== .oldEnergy179BE && p.energySectionSuffix==k) x.amount
  let rail := p.electedDomesticRehabNonLocomotive && 5*p.maximum12MonthCost≤p.rollingStockBasis
  let foreign := p.drilling && p.foreignWell && !p.nonproductive
  let drill := p.drilling && !foreign && !p.deductible59eOr291 && p.electDrilling
  let cap := x.newBuildingOrPermanentImprovement && !Overhead.excepted false x.separatelyAuthorized &&
    !drill && !rail && !foreign
  let s := p.position
  let t := metTest
  let g := baseLine (s.straddle1092 && !s.hedge1256e)
  let pay := s.paymentInPlaceOfDividend>0
  let h := pay && s.soon
  let collateral := baseLine (h && !s.unusual) s.ordinaryIncomeForCollateral
  let blank := taxLine true "Subsection repealed."
  [baseLine (cap || x.restoringExhaustionAlreadyRecovered) x.amount,baseLine cap x.amount,
   money .mining,money .research,money .conservation,money .fertilizer,money .accessibility,
   money .tertiary,money .expensing179,energy "B",energy "C",energy "D",energy "E",
   baseLine x.restoringExhaustionAlreadyRecovered x.amount,blank,baseLine drill x.amount,
   baseLine rail x.amount,blank,taxLine p.replacementTieMethod "Same treatment as wooden ties.",
   g s.addG,g s.addG,g s.remainingCosts,g s.carryingInterestAfterOtherLimits,
   g s.otherCarryingCosts,g s.yieldG,g s.interestAndOID,g s.ordinaryIncome1271etc,
   g (s.dividends-s.drd),g s.paymentsFromSecurityLoan,g (s.paymentInPlaceOfDividend-s.addH),
   t s.hedge1256e,g (s.paymentInPlaceOfDividend-s.addH),t s.obligation1277or1282,
   t h,baseLine pay s.paymentInPlaceOfDividend,numbers (pay && !s.unusual && s.days≤45) s.days,
   baseLine h s.addH ++ baseLine h (s.basisOfCoverStock+s.addH),numbers s.unusual s.yearSpan,
   baseLine s.unusual s.shortSaleProceeds,numbers pay s.days,numbers pay s.identicalOrRightDays,
   numbers pay s.riskDiminishedAdditionalDays,baseLine (h && !s.unusual) s.addH,collateral,collateral,
   baseLine (h && s.unusual) s.paymentInPlaceOfDividend,baseLine pay (s.addH+s.addG),
   t foreign,taxLine foreign "Disapply (c).",baseLine foreign x.amount,
   baseLine (foreign && p.electDrilling) x.amount,
   fractionLine (foreign && !p.electDrilling && p.yearsSincePaid<10) x.amount 10,t p.nonproductive]

def compensatedShort (n : Nat) : MatchedShort :=
  {shortSaleProceeds:=10000,paymentInPlaceOfDividend:=n,ordinaryIncomeForCollateral:=200,
   daysToClose:=47,identicalOrRightDays:=2,straddle1092:=true,interestAndOID:=75}

def closeExample263 : CapitalPlan :=
  {outlay:=⟨false,.none,false,0⟩,position:=compensatedShort 999}

theorem no_second_charge (s : MatchedShort) :
    s.addH+s.addG ≤ s.paymentInPlaceOfDividend+s.carryingInterestAfterOtherLimits+s.otherCarryingCosts := by
  have limit : s.addH ≤ s.paymentInPlaceOfDividend := by unfold MatchedShort.addH; split <;> omega
  unfold MatchedShort.addG MatchedShort.remainingCosts
  split <;> omega

theorem collateral_offset_stops :
    (compensatedShort 999).addH=799 ∧ (compensatedShort 999).addG=125 ∧
    (compensatedShort 1000).addH=1000 ∧ (compensatedShort 1000).addG=0 := by decide

end TaxLaw.IncomeDeductionsLaw
