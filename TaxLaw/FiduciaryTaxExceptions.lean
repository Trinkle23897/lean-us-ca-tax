import TaxLaw.TaxOnFiduciaryInterests

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open FiduciaryLaw (QFTIncome DeathTax reliefAmount)

structure FuneralIncomeYear where
  income : QFTIncome
  cancellationOfCoveredContract : Bool
  distributedPropertyBasis : Option Nat
  sameTrusteeSeries : Bool
  terminatedWithinYear : Bool
  deriving Repr, ToJson, FromJson

def federalFuneral (x : FuneralIncomeYear) : List EstimateLine :=
  let f := x.income.qualified
  let q := FiduciaryLaw.funeralChoice f == .qftBoth
  let tax := FiduciaryLaw.taxEach x.income
  let test (c : Bool) := taxLine c "This requirement is met."
  let days := match f.purchaser with | .deathOnly d => some d | _ => none
  let canceled := x.cancellationOfCoveredContract && f.contractWithFuneralTrade
  [taxLine q "Qualified funeral trust.",
   taxLine q "Exclude subparts B through E.",baseLine q 0,
   taxUnless (FiduciaryLaw.contractOnly {f with foreignTrust:=false} && f.federalElectionInForce)
     f.foreignTrust "The trust meets the definition.",
   test f.contractWithFuneralTrade,test f.solePurposeForTheseServices,
   test f.beneficiariesOnlyPersonsCoveredAtDeath,test f.contributionsOnlyByOrForThosePersons,
   test f.federalElectionInForce,test (FiduciaryLaw.acceptsBuyer f.purchaser),
   numbers (days.any (· < 60)) (days.getD 0) ++
     taxLine (days.any (· ≥ 60)) "The temporary continuation after death has expired.",
   baseLine tax.isSome ((tax.map (·.federalRegular)).getD 0) ++
      missingEstimate (q && tax.isNone) "Supply each interest's income separately.",
   baseLine canceled 0 ++
     baseLine (canceled && x.distributedPropertyBasis.isSome) (x.distributedPropertyBasis.getD 0),
   taxLine (x.sameTrusteeSeries || x.terminatedWithinYear) "Check Treasury's simplified reporting rules."]

def californiaFuneral (x : FuneralIncomeYear) : List EstimateLine :=
  let f := x.income.qualified
  let q := FiduciaryLaw.funeralChoice f == .qftBoth
  let tax := FiduciaryLaw.taxEach x.income
  [taxLine true "Apply §685 with the state modifications.",
   taxLine q "Qualified funeral trust.",taxLine q "Exclude subparts B through E.",
   baseLine q 0,
   taxLine (FiduciaryLaw.contractOnly f) "Apply the federal election result here.",
   taxLine q "The election is deemed made here. No state-only choice.",
   taxLine (FiduciaryLaw.funeralChoice f == .buyerNoSeparateChoice) "Purchaser owns the trust under subpart E.",
   baseLine tax.isSome ((tax.map (·.stateRegular)).getD 0) ++
      missingEstimate (q && tax.isNone) "Supply separate §17041(e) bases for each beneficiary.",
   taxLine x.sameTrusteeSeries "FTB may provide simplified reporting consistent with §685.",
   taxLine true "2025 ends after August 5, 1997.",taxLine true "The 1998 amendment applies."]

def twoFunerals : FuneralIncomeYear := ⟨FiduciaryLaw.twoContracts,true,some 1200,true,false⟩

-- One gift with separate eligibility calculations under §642(c)(2).
-- Retain the state-specific addition to the reserved balance in the
-- unrelated-business calculation, instead of copying the federal cap.
structure FiduciaryGiving where
  additionalReserve : FiduciaryLaw.Reserve
  beforeAdditionalReserve : FiduciaryLaw.TaxableCharity
  barredDueTo508dOr4948c4 : Bool
  deriving Repr, ToJson, FromJson

def giftsInState (ca : Bool) (x : FiduciaryGiving) : Option Nat := do
  if x.barredDueTo508dOr4948c4 then return 0
  let add ← FiduciaryLaw.reserveForCharity ca x.additionalReserve
  let q := x.beforeAdditionalReserve
  let gift := {q with eligibleReserved:=q.eligibleReserved+add}
  match x.additionalReserve.authority with
  | .estate => return FiduciaryLaw.potential642 gift
  | _ => return (← FiduciaryLaw.giftLimit gift).permitted

def giftAllowed (ca : Bool) (x : FiduciaryGiving) : EstimateLine :=
  let v := giftsInState ca x
  baseLine v.isSome (v.getD 0) ++ missingEstimate v.isNone "Verify instrument, funding dates and allowable unrelated-business allocation."

def californiaTrustCharity (x : FiduciaryGiving) : List EstimateLine :=
  let a := FiduciaryLaw.reserveForCharity true x.additionalReserve
  [baseLine a.isSome (a.getD 0) ++ quarterDate true ⟨1970,12,31⟩,giftAllowed true x]

def trustDisallowance (x : FiduciaryGiving) : List EstimateLine :=
  [giftAllowed false x,
   taxLine x.barredDueTo508dOr4948c4 "Disallow the otherwise charitable amount under §508(d) or §4948(c)(4)."]

def datedReserve (day : Nat) : FiduciaryGiving :=
  ⟨FiduciaryLaw.oldTrustAssets day,⟨0,0,80000,0,none,0⟩,false⟩

theorem one_reserve_two_dates :
    giftsInState false (datedReserve 30) = some 0 ∧
    giftsInState true (datedReserve 30) = some 50000 ∧
    giftsInState true (datedReserve 31) = some 0 := by decide

def trustAssetExchange (x : FiduciaryLaw.Exchange) : List EstimateLine :=
  [[clause (x.propertyForInterestInOtherTrustAssets && x.investmentCompanyIfCorporate)
       x.pooledIncomeFund (.dollars (FiduciaryLaw.trustExchange x))],
   taxLine x.pooledIncomeFund "Pooled income fund exception."]

def migratingAssetRows (x : FiduciaryLaw.Outgoing) : List EstimateLine :=
  let q := x.portion
  let r := FiduciaryLaw.recognized684 x
  let sale := r.any (·.treatAsSale)
  let movement := r.isSome && (q.treatedUSTransferToForeign || x.domesticTrustMigratesInstead)
  [[clause movement (!sale) (.dollars ((r.map (·.federalRecognized)).getD 0))] ++
      missingEstimate r.isNone "Verify the transfer, ownership of this portion and regulatory exceptions.",
   baseLine sale q.propertyValue, baseLine sale q.propertyCost,
   taxLine (movement && q.trustNotEstate && (q.deemedOwnerOtherGrounds || TrustIncome.transferor q))
     "Grantor or other person owns this portion under §671.",
   taxLine (movement && x.domesticTrustMigratesInstead) "Deemed transfer immediately before becoming a foreign trust."]

def stateDeathBenefit (q : DeathTax) : List EstimateLine :=
  let v := reliefAmount true q
  [taxLine true "Apply subchapter J subject to state exceptions." ++
     baseLine v.isSome ((v.map (·.taxNotImposed)).getD 0) ++
     missingEstimate v.isNone "Verify the date, status and reserved taxes.",
   baseLine (v.isSome && FiduciaryLaw.years692 q.when == some .chapter1ExceptReserved)
     ((v.map (·.deemedPayment)).getD 0)]

def decedentForgiveness (q : DeathTax) : List EstimateLine :=
  let w := q.when
  let v := reliefAmount false q
  let category := FiduciaryLaw.years692 w
  let qualified := v.isSome && category != some .outside
  let amount := (v.map (·.taxNotImposed)).getD 0
  let inService := match w.route with | .service .. => true | _ => false
  let attack := match w.route with | .specified .. => true | _ => false
  let action := match w.route with | .employed _ _ a => some a | _ => none
  let a := action.getD ⟨.other,false,false,false⟩
  let gov := qualified && action.isSome
  let target := action.isSome && a.directedAt != .other
  let specified := v.isSome && category == some .chapter1ExceptReserved
  let last := w.year == w.deathYear
  let dates := match w.route with
    | .specified d wound illness prohibited =>
      (FiduciaryLaw.specifiedEvent d wound false,FiduciaryLaw.specifiedEvent d false illness,prohibited)
    | _ => (false,false,false)
  [taxLine (qualified && inService) "Active-duty combat-zone relief." ++
     missingEstimate v.isNone "Verify governing death, injury, service and determination dates and reserved tax.",
   baseLine (inService && category == some .subtitleA) amount,
   baseLine (category == some .unpaidBeforeService) ((v.map (·.cannotAssessAbateOrRefund)).getD 0),
   numbers (w.missing6013 && w.validDates) w.deathYear ++
     taxLine (inService && w.limited) "Missing status alone cannot extend relief this far past termination.",
   taxLine gov "Qualifying U.S. employee injury.",baseLine (gov && last) amount,baseLine (gov && !last) amount,
   taxLine (action.isSome && FiduciaryLaw.qualifiesAction a) "Covered action.",
   taxLine (target && a.terroristActivityByPreponderance) "Meets the evidentiary standard.",
   taxUnless (target && a.armedForcesAndAggressionOrThreat) a.trainingExercise "Military action.",
   taxLine (action.isSome && a.trainingExercise) "Exclude training from the military category.",
   taxLine (action.isSome && a.directedAt == .participatingMultinationalForce) "Treat as an ally.",
   taxLine specified "Chapter 1 relief less reserved tax.",baseLine (specified && last) amount,
   baseLine (specified && !last) amount,
   baseLine (specified && last) ((v.map (·.deemedPayment)).getD 0),
   baseLine (specified && FiduciaryLaw.reserveApplies q) q.reservedOnlyTax,
   taxLine (specified && q.deferredPayNormallyPayableAfterDeath) "Reserve tax on deferred compensation payable after death.",
   taxLine (specified && q.butForActionOn.any (fun d => d.stamp > FiduciaryLaw.cutoff692 q))
      "Reserve tax on the accelerated amount.",
   taxLine (specified && attack) "Specified victim.",
   taxLine (specified && dates.1) "Covered injury date.",
   taxLine (specified && dates.2.1) "Covered illness and date.",
   taxLine dates.2.2 "Excluded under the Attorney General identification rule.",
   quarterDate (specified && !attack) w.death]

theorem deaths_same_base (q : DeathTax) :
    (reliefAmount false q).map (·.taxNotImposed) = (reliefAmount true q).map (·.taxNotImposed) := by
  unfold reliefAmount
  cases FiduciaryLaw.years692 q.when with
  | none => rfl
  | some s => cases s <;> simp; split <;> rfl

end TaxLaw.IncomeDeductionsLaw
