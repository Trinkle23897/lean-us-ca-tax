import TaxLaw.SingleRuleBinding
import TaxLaw.LienCalendar
import TaxLaw.LocalRate
import TaxLaw.MandatedCosts
import TaxLaw.RecordedSecurity
import TaxLaw.SeparateRoll
import TaxLaw.TaxReimbursement

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedLevyQuestion where
  | rollOrderCA2152_5 («timely» : Bool) («stillEffective» : Bool) («n» : Nat)
  | parcelSecurityCA2187 («principal» : Nat) («penalties» : Nat) («interest» : Nat) («redemption» : Nat)
  | otherOwnerCA2188_1 («different» : Bool) («otherParcelOwned» : Bool) («mark» : Bool)
  | sameLandCA2188 («taxable» : Bool) («sameAssessee» : Bool)
  | condoCA2188_3 («inFee» : Bool) («writtenRecord» : Bool) («sameDivision» : Bool)
  | stateBilledCA2189_1 («late» : Bool) («outstandingAfterJune» : Bool)
  | clearanceCA2189_8 («applied» : Bool) («noneLikely» : Bool) («paid» : Bool) («arranged» : Bool)
  | veteransBoardCA2190_1 («delinquent» : Bool) («tax» : Nat) («penalties» : Nat) («costs» : Nat)
  | interestItselfCA2190_2 («possessory» : Bool) («separateImprovement» : Bool) («exempt» : Bool) («mark» : Bool)
  | noRecordCA2191_10 («limitCents» : Nat) («principal» : Nat)
  | statePriorityCA2192_1 («chapterReal» : Bool) («publicImprovement» : Bool)
  | officerProceedsCA2192_2 («official» : Bool) («taxSale» : Bool) («mortgageSale» : Bool) («g» : Nat) («e» : Nat) («d» : Nat)
  | definitionsCA2201 («contrary» : Bool)
  | adValoremCA2202 («rateApplied» : Bool) («valueAssessed» : Bool)
  | classifiedCA2204 («statutory» : Bool) («different» : Bool)
  | judicialCA2205 («order» : Date) («incurred» : Date) («isFinal» : Bool) («condemnation» : Bool) («newPerformance» : Bool) («failedStateMandate» : Bool)
  | federalCostsCA2206 («date» : Date) («federalDuty» : Bool) («stateToPreventPenalty» : Bool) («paid» : Bool) («optional» : Bool)
  | ballotCostsCA2206_5 («date» : Date) («express» : Bool) («statewide» : Bool) («financed» : Bool)
  | legislatedCA2210 («byLegislature» : Bool) («enacted» : Date)
  | livingCA2212 («priorApr» : Nat) («nowApr» : Nat)
  | rateDefinitionCA2213 («perAssessedUnit» : Bool) («landOnly» : Bool) («landWithBuildings» : Bool)
  | salesDefinitionCA2214 («cityOrCounty» : Bool) («partOneHalf» : Bool) («loss» : Nat)
  | specialCA2215 («limitedLocalFunction» : Bool) («excluded» : Bool) («taxAuthority» : Bool) («allocation95» : Bool) («formationPower» : Bool)
  | deemedSpecialCA2216 («countyFreeLibrary» : Bool) («countyFireProtection» : Bool) («countyRoadDistrict» : Bool)
  | reviewBudgetCA2230_5 («year» : Nat) («netProperty» : Nat) («netSales» : Nat)
  | reduceNextCA2237_4 («failedOct1» : Bool) («prior» : Nat)
  | articleAppliesCA2240 («provisionNo» : Nat)
  | financeHearingCA2242 («counselRequired» : Bool)
  | estimatedYearsCA2243 («begins» : Date)
  | floorCA2244 («amended» : Bool) («requiresPayment» : Bool)
  | detentionCA2246_2 («covered» : Bool) («officialFinding» : Bool) («priorTotal» : Nat) («statewideIncrease» : Nat) («qualifyingExcess» : Nat)
  | outsideLimitCA2260 («coveredDebt» : Bool) («noteInterestSource» : Bool) («refundOrListed» : Bool) («pensionApproved» : Bool) («charterFund» : Bool) («charterBenefit» : Bool) («superintendent» : Bool)
  | adjust135CA2260_5 («ratiosDiffer» : Bool) («presentationDiffers» : Bool)
  | countyBaseCA2261 («later» : Bool) («first» : List Nat) («second» : List Nat)
  | auditTransferCA2261_2 («qualifies» : Bool) («year» : Nat) («begins» : Nat) («priorService» : Nat) («nextValue» : Nat)
  | successorCA2262_2 («newByCity» : Bool) («sameServiceAndArea» : Bool) («formerStops» : Bool) («oldRate» : Nat)
  deriving Repr, ToJson, FromJson

def recordedLevyPlan : RecordedLevyQuestion → Plan Finding
  | .rollOrderCA2152_5 a0 a1 a2 =>
    let d : SourceReading.Decision Nat := LevyAuthority.rollOrder.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2152.5",[[computed d]]⟩
  | .parcelSecurityCA2187 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Nat := LevyAuthority.parcelSecurity.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"2187",[[computed d]]⟩
  | .otherOwnerCA2188_1 a0 a1 a2 =>
    let d : SourceReading.Decision (Bool × Bool) := LevyAuthority.otherOwner.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2188.1",[[computed d]]⟩
  | .sameLandCA2188 a0 a1 =>
    let d : SourceReading.Decision Bool := LevyAuthority.sameLand.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2188",[[predicate d]]⟩
  | .condoCA2188_3 a0 a1 a2 =>
    let d : SourceReading.Decision String := LevyAuthority.condo.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2188.3",[[computed d]]⟩
  | .stateBilledCA2189_1 a0 a1 =>
    let d : SourceReading.Decision (Bool × Bool) := LevyAuthority.stateBilled.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2189.1",[[computed d]]⟩
  | .clearanceCA2189_8 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Bool × Bool) := LevyAuthority.clearance.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"2189.8",[[computed d]]⟩
  | .veteransBoardCA2190_1 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Nat := LevyAuthority.veteransBoard.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"2190.1",[alternative d (a0) (a1+a2+a3) (0) rfl]⟩
  | .interestItselfCA2190_2 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := LevyAuthority.interestItself.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"2190.2",[[predicate d]]⟩
  | .noRecordCA2191_10 a0 a1 =>
    let d : SourceReading.Decision (Bool × Nat) := LevyAuthority.noRecord.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2191.10",[[computed d]]⟩
  | .statePriorityCA2192_1 a0 a1 =>
    let d : SourceReading.Decision Bool := LevyAuthority.statePriority.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2192.1",[[predicate d]]⟩
  | .officerProceedsCA2192_2 a0 a1 a2 a3 a4 a5 =>
    let d : SourceReading.Decision (Option Nat) := LevyAuthority.officerProceeds.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4,a5))
    ⟨"2192.2",[[optional d]]⟩
  | .definitionsCA2201 a0 =>
    let d : SourceReading.Decision Bool := LevyAuthority.definitions.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"2201",[[predicate d]]⟩
  | .adValoremCA2202 a0 a1 =>
    let d : SourceReading.Decision Bool := LevyAuthority.adValorem.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2202",[[predicate d]]⟩
  | .classifiedCA2204 a0 a1 =>
    let d : SourceReading.Decision Bool := LevyAuthority.classified.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2204",[[predicate d]]⟩
  | .judicialCA2205 a0 a1 a2 a3 a4 a5 =>
    let d : SourceReading.Decision Bool := LevyAuthority.judicial.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4,a5))
    ⟨"2205",[[predicate d]]⟩
  | .federalCostsCA2206 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Bool := LevyAuthority.federalCosts.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"2206",[[predicate d]]⟩
  | .ballotCostsCA2206_5 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := LevyAuthority.ballotCosts.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"2206.5",[[predicate d]]⟩
  | .legislatedCA2210 a0 a1 =>
    let d : SourceReading.Decision Bool := LevyAuthority.legislated.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2210",[[predicate d]]⟩
  | .livingCA2212 a0 a1 =>
    let d : SourceReading.Decision (Option (Int × Nat)) := LevyAuthority.living.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2212",[[optional d]]⟩
  | .rateDefinitionCA2213 a0 a1 a2 =>
    let d : SourceReading.Decision (Bool × Bool) := LevyAuthority.rateDefinition.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2213",[[computed d]]⟩
  | .salesDefinitionCA2214 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := LevyAuthority.salesDefinition.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2214",[[predicate d]]⟩
  | .specialCA2215 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Bool := LevyAuthority.special.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"2215",[[predicate d]]⟩
  | .deemedSpecialCA2216 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := LevyAuthority.deemedSpecial.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2216",[[predicate d]]⟩
  | .reviewBudgetCA2230_5 a0 a1 a2 =>
    let d : SourceReading.Decision (Option Nat) := LevyAuthority.reviewBudget.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2230.5",[[optional d]]⟩
  | .reduceNextCA2237_4 a0 a1 =>
    let d : SourceReading.Decision Nat := LevyAuthority.reduceNext.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2237.4",[[computed d]]⟩
  | .articleAppliesCA2240 a0 =>
    let d : SourceReading.Decision Bool := LevyAuthority.articleApplies.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"2240",[[predicate d]]⟩
  | .financeHearingCA2242 a0 =>
    let d : SourceReading.Decision (Option String) := LevyAuthority.financeHearing.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"2242",[[optional d]]⟩
  | .estimatedYearsCA2243 a0 =>
    let d : SourceReading.Decision Nat := LevyAuthority.estimatedYears.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"2243",[[computed d]]⟩
  | .floorCA2244 a0 a1 =>
    let d : SourceReading.Decision (Option String) := LevyAuthority.floor.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2244",[[optional d]]⟩
  | .detentionCA2246_2 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision (Option (Nat × Nat)) := LevyAuthority.detention.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"2246.2",[[optional d]]⟩
  | .outsideLimitCA2260 a0 a1 a2 a3 a4 a5 a6 =>
    let d : SourceReading.Decision Bool := LevyAuthority.outsideLimit.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4,a5,a6))
    ⟨"2260",[[predicate d]]⟩
  | .adjust135CA2260_5 a0 a1 =>
    let d : SourceReading.Decision Bool := LevyAuthority.adjust135.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2260.5",[[predicate d]]⟩
  | .countyBaseCA2261 a0 a1 a2 =>
    let d : SourceReading.Decision Nat := LevyAuthority.countyBase.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2261",[[computed d]]⟩
  | .auditTransferCA2261_2 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision (Option (Nat × Nat)) := LevyAuthority.auditTransfer.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"2261.2",[[optional d]]⟩
  | .successorCA2262_2 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Nat := LevyAuthority.successor.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"2262.2",[alternative d (a0 && a1 && a2) (a3) (0) rfl]⟩

def recordedLevyRule := readPlan recordedLevyPlan
theorem recordedLevy_cases (k : String) (x : RecordedLevyQuestion) (v : Judgments Finding) :
    resolve (recordedLevyRule k) x = some v ↔ permits (recordedLevyRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
