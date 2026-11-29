import TaxLaw.CorporateDividends
import TaxLaw.StockRollover

namespace TaxLaw.Disposition
open SourceReading

/-! §1061. Use gains after all portfolio exclusions under regulations.
    Classification findings include indirect service connections,
    pass-through adjustments, and exceptions to corporate status. -/
structure Carry where
  heldAnyTime : Bool
  substantialServicesSelfOrRelated : Bool
  regularContinuousSubstantial : Bool
  raisesOrReturnsCapital : Bool
  investsDisposesIdentifiesOrDevelopsSpecifiedAssets : Bool
  onlyServesEmployerOutsideBusiness : Bool
  eligibleCorporateHolder : Bool
  capitalCommensurateWithContributionOrTaxed83 : Bool
  netLongOneYearRule : Nat
  netLongThreeYearRule : Nat
  transferred : Bool
  family318 : Bool
  commonServiceCalendarYearsAgo : Option Nat
  allocableGainAssetsAtMostThreeYears : Nat
  transferAlreadyShort : Nat

def carried (p : Carry) := p.heldAnyTime && p.substantialServicesSelfOrRelated &&
  p.regularContinuousSubstantial && p.raisesOrReturnsCapital &&
  p.investsDisposesIdentifiesOrDevelopsSpecifiedAssets && !p.onlyServesEmployerOutsideBusiness &&
  !p.eligibleCorporateHolder && !p.capitalCommensurateWithContributionOrTaxed83

def connectedTransfer (p : Carry) := p.transferred &&
  (p.family318 || p.commonServiceCalendarYearsAgo.any (· ≤ 3))

def carryTerms (p : Carry) :=
  let a := p.netLongOneYearRule - p.netLongThreeYearRule
  let d := if connectedTransfer p then p.allocableGainAssetsAtMostThreeYears - p.transferAlreadyShort else 0
  (a,d) -- convert, then include the additional amount; reporting still required

def interestTransfer : Article "US:1061" := ⟨direct carried carryTerms⟩

theorem no_second_conversion (p : Carry)
    (already : p.allocableGainAssetsAtMostThreeYears ≤ p.transferAlreadyShort) :
    (carryTerms p).2 = 0 := by unfold carryTerms; dsimp; split <;> omega

structure FarmSale where
  yearBegins : Nat
  gain : Nat
  usReal : Bool
  usedBySelfOrLeasedToQualifiedFarmerSubstantiallyAllTen : Bool
  enforceableFarmOnlyTenMoreYears : Bool
  individualActivelyFarmingBuyer : Bool
  timelyOwnerElection : Bool
  netRegularWith : Nat
  netRegularExcludingGain : Nat

def eligibleFarm (f : FarmSale) := f.yearBegins > 20250704 && f.gain > 0 && f.usReal &&
  f.usedBySelfOrLeasedToQualifiedFarmerSubstantiallyAllTen && f.enforceableFarmOnlyTenMoreYears &&
  f.individualActivelyFarmingBuyer && f.timelyOwnerElection

theorem calendar_2025 (f : FarmSale) (start : f.yearBegins ≤ 20250704) :
    eligibleFarm f = false := by simp [eligibleFarm,show ¬ f.yearBegins > 20250704 by omega]

inductive FarmEvent where
  | normal | lateAddition | deathIndividual
  | liquidationCTrustEstateOrBusinessCessationC (bankruptcy : Bool)
  | substantialSaleCTrustEstate (bankruptcy secretaryAssumption : Bool)
  | deficiency (amount : Nat) (arrived : Fin 5) (negligenceDisregardFraud : Bool)

inductive Payment where
  | equalQuartersDueEachReturnUnextended (numerator : Nat) -- copy of restriction required
  | failureDay | deathYearDue | eventDay | dayBeforePetition | buyerAssumes
  | deficiencyQuarters (dueOnDemand future : Nat)
  | noInstallmentRelief
  deriving DecidableEq

def payment (f : FarmSale) : FarmEvent → Payment
  | .normal => .equalQuartersDueEachReturnUnextended (f.netRegularWith-f.netRegularExcludingGain)
  | .lateAddition => .failureDay
  | .deathIndividual => .deathYearDue
  | .substantialSaleCTrustEstate _ true => .buyerAssumes
  | .liquidationCTrustEstateOrBusinessCessationC b | .substantialSaleCTrustEstate b false =>
      if b then .dayBeforePetition else .eventDay
  | .deficiency n k negligent => if negligent then .noInstallmentRelief else
      .deficiencyQuarters (k.val*n) ((4-k.val)*n)

def farmland : Article "US:1062" := ⟨direct (fun x : FarmSale × FarmEvent => eligibleFarm x.1)
  (fun x => payment x.1 x.2)⟩

theorem buyer_exception (f : FarmSale) (petition : Bool) :
    payment f (.substantialSaleCTrustEstate petition true) = .buyerAssumes ∧
    payment f (.substantialSaleCTrustEstate true false) = .dayBeforePetition := ⟨rfl,rfl⟩

inductive Appointee where | executive | judicialSectionB6 | specialOrOther
  deriving DecidableEq
inductive Authority where | presidentOrOGE | judicialConferenceOrDesignee | other
  deriving DecidableEq

structure Replacement1043 where
  date : Date
  unusedCost : Nat
  eligibleUSDebtOrApprovedDiversifiedFund : Bool
  costBasisButFor1043 : Bool

structure ExitSale where
  office : Appointee
  sellerSelfAttributedFamilyOrQualifiedTrustee : Bool
  issuer : Authority
  writtenIdentifiesSpecificAssetAndConflictOrConfirmationCondition : Bool
  pursuantToCertificateAndElection : Bool
  sold : Date
  proceeds : Nat
  gain : Nat
  purchasesInOrder : List Replacement1043

def certified (e : ExitSale) := e.sellerSelfAttributedFamilyOrQualifiedTrustee &&
  e.writtenIdentifiesSpecificAssetAndConflictOrConfirmationCondition && e.pursuantToCertificateAndElection &&
  ((e.office == .executive && e.issuer == .presidentOrOGE) ||
   (e.office == .judicialSectionB6 && e.issuer == .judicialConferenceOrDesignee))

-- Reuse only the 60-day window and the mechanical acquisition-order
-- allocation. No small-business stock qualification is imposed here.
def exitPurchases (s : ExitSale) : List Roll.Replacement :=
  s.purchasesInOrder.map fun c => ⟨c.date,c.unusedCost,0,
    some (c.eligibleUSDebtOrApprovedDiversifiedFund && c.costBasisButFor1043)⟩
def exitTerms (s : ExitSale) :=
  let ps := exitPurchases s
  let d := Roll.postpone s.gain s.proceeds (Roll.costTotal s.sold ps)
  (s.gain-d,(Roll.assign s.sold d ps).map (·.deferred))

def divest : Article "US:1043" := ⟨direct certified exitTerms⟩

theorem divestiture_basis (s : ExitSale) (h : s.gain ≤ s.proceeds) :
    (exitTerms s).1 + (exitTerms s).2.sum = s.gain := by
  have t := Roll.gain_conservation s.gain s.proceeds (Roll.costTotal s.sold (exitPurchases s)) h
  unfold exitTerms; dsimp only
  rw [Roll.assigned_once]
  omega

end TaxLaw.Disposition
