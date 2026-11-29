import TaxLaw.AuthorizedWager
namespace TaxLaw.SpecialExcise
open SourceReading Procedure Merchants Lean
structure Repurchase where
  domesticEstablishedMarket : Bool
  fundREITorRIC : Bool
  issuerAcquisitionsClassedAsRepurchases : Nat
  specifiedAffiliateFromOutsiders : Nat
  exceptionReorganization : Nat
  exceptionRetirement : Nat
  ordinaryDealerException : Nat
  dividends : Nat
  qualifyingNewIssuance : Nat
  deriving Repr,ToJson,FromJson
def grossFMV (r : Repurchase) := r.issuerAcquisitionsClassedAsRepurchases+r.specifiedAffiliateFromOutsiders
def corporateExceptions (r : Repurchase) :=
  r.exceptionReorganization + r.exceptionRetirement + r.ordinaryDealerException + r.dividends
def buybackCents (r : Repurchase) :=
  if !r.domesticEstablishedMarket || r.fundREITorRIC || grossFMV r≤1000000 then 0
  else grossFMV r - corporateExceptions r - r.qualifyingNewIssuance
def sharePurchase : Article "US:4501" := ⟨onFacts buybackCents⟩
theorem no_buyback_below (r : Repurchase) (small : grossFMV r≤1000000) :
   buybackCents r = 0 := by simp [buybackCents,small]
theorem no_million_subtraction (r : Repurchase)
   (market : r.domesticEstablishedMarket) (ordinary : r.fundREITorRIC=false)
   (large : 1000000 < grossFMV r) :
    buybackCents r = grossFMV r - (corporateExceptions r + r.qualifyingNewIssuance) := by
  simp [buybackCents,market,ordinary,Nat.not_le.mpr large]; omega
structure Buyback where
  company : Corp.Corporation2025
  book : Repurchase
  domesticOrdinaryCSeparateIncomeAdjustmentsAndDollarFMVsVerifiedNonoverlapping : Bool
  deriving Repr,ToJson,FromJson
structure Issuer where
  incomeTaxUS : Nat
  incomeTaxCA : Int
  grossBeforeExceptions : Nat
  onePercentUnroundedCents : Nat
  combinedUnroundedCents : Int
  deriving Repr,DecidableEq,ToJson
def addExcise (both : Corp.Both) (r : Repurchase) : Issuer :=
  ⟨both.federal.netTax,both.california.tax,grossFMV r,buybackCents r,100*both.netTax+buybackCents r⟩
def issuer (x : Buyback) : Except String Issuer := do
  if !x.domesticOrdinaryCSeparateIncomeAdjustmentsAndDollarFMVsVerifiedNonoverlapping ||
    x.book.fundREITorRIC || corporateExceptions x.book > grossFMV x.book then
    throw "Use a domestic ordinary C and verified §275 and independent CA adjustments. Exclude a §4501(d) foreign transaction."
  return addExcise (← Corp.calculate x.company) x.book
def buying (more issuance : Nat) : Buyback :=
  ⟨Cases.company,⟨true,false,900000,100000+more,0,0,0,0,issuance⟩,true⟩
structure Reserve where
  qualifyingAndNotExcepted : Bool
  ordinaryNonnegative : Nat
  netCapitalNonnegativeThroughApplicableEnd : Nat
  distributedBase : Nat
  priorDistributed : Nat
  priorGrossedRequired : Nat
def shortage (reit : Bool) (x : Reserve) :=
  let r := (if reit then 850 else 980)*x.ordinaryNonnegative +
     (if reit then 950 else 982)*x.netCapitalNonnegativeThroughApplicableEnd +
     1000*(x.priorGrossedRequired-x.priorDistributed)
  r - 1000*(x.distributedBase+(x.priorDistributed-x.priorGrossedRequired))
def insufficient (reit : Bool) :=
  direct Reserve.qualifyingAndNotExcepted (fun q => 4*shortage reit q) -- thousandths of cent
def trustCharge : Article "US:4981" := ⟨insufficient true⟩
def regulatedCharge : Article "US:4982" := ⟨insufficient false⟩
def issueFee : Article "US:4701" :=
  ⟨direct (fun q : Bool × Nat × Date × Date => q.1 && q.2.2.1.stamp≤q.2.2.2.stamp)
    (fun (_registrationRequiredNotRegistered,principal,issued,matures) => principal*(matures.year+1-issued.year))⟩
def advocates : Article "US:4912" :=
  ⟨direct (fun q : Bool × Nat × Nat × Bool × Bool => q.1)
   (fun (_coveredLost501c3ByLobbying,organization,managerKnowingAgreement,notWillful,reasonable) =>
     (5*organization,if notWillful && reasonable then 0 else 5*managerKnowingAgreement))⟩
def relocated : Article "US:4985" :=
  ⟨direct (fun q : Bool × Nat => q.1)
    (fun (_disqualifiedExpatriateAllGatesMet,reportableShareCompensationInPeriodIncludingFamily) =>
     20*reportableShareCompensationInPeriodIncludingFamily)⟩
def planDefect : Article "US:5000" :=
  ⟨direct (fun q : Bool × Bool × Nat => !q.1 && q.2.1)
     (fun (_governmentEmployer,_contributesToNonconformingPlan,expensesAllPlans) => 25*expensesAllPlans)⟩
def tan : Article "US:5000B" :=
  ⟨direct (fun q : Bool × Bool × Nat => q.1 && !q.2.1)
    (fun (_coveredIndoorService,_licensedMedicalPhototherapy,pretax) => 10*pretax)⟩
def procurement : Article "US:5000C" :=
   ⟨direct (fun q : Bool × Bool × Bool × Nat => q.1 && q.2.1 && !q.2.2.1)
      (fun (_foreignPerson,_specifiedProcurement,_exceptedTreatyOrOther,payment) => 2*payment)⟩
def share (d : Nat) := if d≤90 then 65 else if d≤180 then 75 else if d≤270 then 85 else 95
def designated : Article "US:5000D" :=
  ⟨direct (fun q : Bool × Nat × Nat => q.1 && q.2.1>0)
    (fun (_taxableSaleAfterSuspensionChecks,ordinal,netPrice) => (netPrice*share ordinal,100-share ordinal))⟩
theorem inclusive_rate (d price : Nat) :
    0 < 100 - share d ∧
    100*(price*share d) = share d * (price*share d + (100-share d)*price) := by
  unfold share
  split <;> (try split) <;> (try split) <;> omega
end TaxLaw.SpecialExcise
