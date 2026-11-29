import TaxLaw.PartEntities

namespace TaxLaw.Conform
open Lean SourceReading

/-- Items are allocated once. Energy routes introduced by PL
    119-21 §70524 have no effect until years beginning in 2026. -/
inductive QIncome where
  | interest (financeInsurance excluded856f : Bool)
  | dividend | realRentAsModified | dispositionOfReal | eligibleResourceOrTransport
  | extra70524 | gainOnPropertyHeldForEligibleIncome
  | commoditiesOfSpecialPartnership | eligible851or856 | other
  deriving Repr, DecidableEq, FromJson, ToJson

def qualifyingType (yr : Nat) : QIncome → Bool
  | .interest a b => !(a || b)
  | .extra70524 => yr ≥ 2026
  | .other => false
  | _ => true

def attributePartnerStockForRent (valueBps : Nat) := valueBps ≥ 500 |> decide
def inventoryRealRevenue (revenue _inventoryCost : Nat) := revenue

structure QualificationYear where
  gross : Nat
  qualifying : Nat
  inadvertentFinding : Bool
  curedInReasonableTime : Bool
  agreedAdjustmentOrPayment : Bool
  deriving Repr, ToJson, FromJson

def passes90 (p : QualificationYear) :=
  p.gross > 0 && 10*p.qualifying ≥ 9*p.gross
def safeYear (p : QualificationYear) :=
  passes90 p || (p.inadvertentFinding && p.curedInReasonableTime && p.agreedAdjustmentOrPayment)

structure Predecessor where
  existing10211 : Bool
  neverCorporate1988Through1997EvenIgnoring90 : Bool
  electedAndConsentedFirstYearAfter1997 : Bool
  everRevoked : Bool
  substantialNewLineSince1997 : Bool
  deriving Repr, ToJson, FromJson

def grandfather (p : Predecessor) :=
  p.existing10211 && p.neverCorporate1988Through1997EvenIgnoring90 &&
    p.electedAndConsentedFirstYearAfter1997 && !p.everRevoked && !p.substantialNewLineSince1997

structure PublicInterest where
  establishedMarket : Bool
  readilyTradableOrSubstantialEquivalent : Bool
  ricIfDomestic : Bool
  specialCommodityException : Bool
  satisfiesHistorySinceFirstPublic1988Forward : Bool
  current : QualificationYear
  history : Predecessor
  firstYearUnderCorporateRule : Bool
  activeBusinessGrossIncludingLowerTiers : Nat
  caReportableActiveGrossIncludingLowerTiers : Nat
  classificationsAndHistoryEstablished : Bool
  deriving Repr, ToJson, FromJson

def traded (p : PublicInterest) := p.establishedMarket || p.readilyTradableOrSubstantialEquivalent
def passiveGross (p : PublicInterest) :=
  (!p.ricIfDomestic || p.specialCommodityException) &&
    p.satisfiesHistorySinceFirstPublic1988Forward && safeYear p.current

def elected87 (p : PublicInterest) := traded p && grandfather p.history
def ptpCompany (x : PublicInterest) := traded x && !elected87 x && !passiveGross x

def testedPTP (x : PublicInterest) :=
  x.classificationsAndHistoryEstablished && x.current.gross > 0 && x.current.qualifying ≤ x.current.gross

structure Classification where
  publicPartnership : Bool
  incomeRoute : Bool
  binding1987 : Bool
  company : Bool
  assetsForStockThenLiquidation : Bool
  partnershipTaxUS : Nat
  partnershipTaxCA : Nat
  deriving Repr, DecidableEq, ToJson

def ptp (x : PublicInterest) : Classification :=
  let s := elected87 x
  let c := ptpCompany x
  ⟨traded x,passiveGross x,s,c,c && x.firstYearUnderCorporateRule,
   if s then (35*x.activeBusinessGrossIncludingLowerTiers+500)/1000 else 0,
   if s then (x.caReportableActiveGrossIncludingLowerTiers+50)/100 else 0⟩

def publiclyTraded : Article "US:7704" := ⟨direct testedPTP ptp⟩
def partnershipOverride : Article "CA:17008.5" := ⟨direct testedPTP ptpCompany⟩
def companyPartnership : Article "CA:23038.5" := ⟨direct testedPTP ptp⟩

theorem first_day (p : PublicInterest) :
    (ptp p).assetsForStockThenLiquidation = true ↔ traded p = true ∧
    elected87 p = false ∧ passiveGross p = false ∧ p.firstYearUnderCorporateRule = true := by
  simp [ptp,ptpCompany,and_assoc]

theorem binding_revocation (x : PublicInterest) (prev : x.history.everRevoked = true) :
    (ptp x).partnershipTaxCA = 0 ∧ (ptp x).partnershipTaxUS = 0 := by
  simp [ptp,elected87,grandfather,prev]

def classifyPublic (p : PublicInterest) : Except String Classification :=
  if testedPTP p then .ok (ptp p) else .error "Review 1987 history, gross income and partnership exceptions"

def energyPartnership (grossEligible : Nat) (old : Bool) : PublicInterest :=
  ⟨true,false,false,false,true,⟨1000000,grossEligible,false,false,false⟩,
    ⟨old,old,old,false,false⟩,true,1000000,400000,true⟩

theorem electing_rates :
    let p := ptp (energyPartnership 899999 true)
    p.partnershipTaxUS = 35000 ∧ p.partnershipTaxCA = 4000 ∧ p.company = false ∧
    qualifyingType 2025 .extra70524 = false := by decide +kernel

end TaxLaw.Conform
