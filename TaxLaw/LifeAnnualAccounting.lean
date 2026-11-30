import TaxLaw.DistributionsToPolicyholders
import TaxLaw.InsuranceCorporationTax

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open California (Date)

inductive LifeMethod where
  | accrual | permittedCombinationExcludingCash | other
  deriving Repr, DecidableEq, FromJson, ToJson
structure AnnualLifeMethod where
  method : LifeMethod
  annualStatementConsistentAsPermitted : Bool
  reasonableRegularBondMethod : Bool
  prescribedMethodIfOther : Bool
  bond171d : Bool
  premiumBeforeConversionValue : Nat
  conversionFeature : Nat
  currentAmortization : Nat
  undiscountedAccrual : Nat
  discountExemptInterest103 : Bool
  originalIssueDiscount1273 : Bool
  reserveItemPremiumRequired : Bool
  reserveIDs : List Nat
  deductionIDsIncludingIncreases : List Nat
  prevailingRateBP : Nat
  guaranteedBP : Nat
  guaranteeThrough : Date
  reserveAsOf : Date
  daysInPeriod : Nat
  shortPeriodProjectableAmount : Nat
  deriving Repr, FromJson, ToJson

def canUseLifeMethod (x : AnnualLifeMethod) :=
  x.method != .other && x.annualStatementConsistentAsPermitted
def validatedLifeBonds (x : AnnualLifeMethod) :=
  (x.reasonableRegularBondMethod || x.prescribedMethodIfOther) &&
    x.conversionFeature + x.currentAmortization ≤ x.premiumBeforeConversionValue
def accrueDiscount811 (x : AnnualLifeMethod) :=
  if !x.bond171d || x.originalIssueDiscount1273 || x.discountExemptInterest103
  then x.undiscountedAccrual else 0
def uniqueLifeItems (x : AnnualLifeMethod) :=
  (x.reserveIDs.isEmpty || x.reserveItemPremiumRequired) && decide x.reserveIDs.Nodup &&
    decide x.deductionIDsIncludingIncreases.Nodup
def guaranteeCutoff811 (x : AnnualLifeMethod) :=
  if x.guaranteedBP > x.prevailingRateBP && x.guaranteeThrough.stamp > x.reserveAsOf.stamp
    then x.reserveAsOf else x.guaranteeThrough
def lifeAccountRows (x : AnnualLifeMethod) : List Finding :=
  let m := canUseLifeMethod x
  let b := validatedLifeBonds x
  let validDates := x.reserveAsOf.valid2025 && x.guaranteeThrough.valid
  let excess := x.guaranteedBP > x.prevailingRateBP
  let beyond := validDates && x.guaranteeThrough.stamp > x.reserveAsOf.stamp
  [reviewIf (!m) "Check permissible accrual and consistent annual statement computation.",
   instructionIf (x.method == .accrual) "Use accrual.",
   instructionIf (x.method == .permittedCombinationExcludingCash) "Use the permitted combination with accrual.",
   instructionIf m "Follow NAIC annual statement requirements subject to statutory overrides.",
   amountIf b x.currentAmortization ++ amountIf b (accrueDiscount811 x) ++
     reviewIf (!b) "Verify regular or prescribed methods and nonconvertible premium.",
   instructionIf (b && x.reasonableRegularBondMethod) "Apply the reasonable regular method.",
   instructionIf (b && !x.reasonableRegularBondMethod) "Apply the prescribed method.",
   instructionIf (b && x.bond171d) "Determine the §171(b) amount as if the election were made.",
   amountIf b (x.premiumBeforeConversionValue-x.conversionFeature),
   amountIf (b && x.bond171d) (accrueDiscount811 x),
   amountIf (b && x.discountExemptInterest103) x.undiscountedAccrual,
   amountIf (b && x.originalIssueDiscount1273) x.undiscountedAccrual,
   reviewIf (!uniqueLifeItems x) "Resolve premium inclusion and repeated reserve or deduction entries.",
   amountIf (!x.reserveItemPremiumRequired) 0,
   countIf (decide x.reserveIDs.Nodup) x.reserveIDs.length,
   countIf (decide x.deductionIDsIncludingIncreases.Nodup) x.deductionIDsIncludingIncreases.length,
   instructionIf (excess && beyond) "Adjust interest for reserve computations other than §816 classification.",
   ratioIf excess (x.guaranteedBP-x.prevailingRateBP) 10000,dateIf beyond x.guaranteeThrough,
   dateIf validDates (guaranteeCutoff811 x),
   shareIf (0 < x.daysInPeriod && x.daysInPeriod < 365 && x.reserveAsOf.valid2025)
     (365*x.shortPeriodProjectableAmount) x.daysInPeriod ++
     instructionIf (0 < x.daysInPeriod && x.daysInPeriod < 365) "Annualize the appropriate short-period figures by daily projection under regulations in place of §443."]

def lifeInterestMethod : AnnualLifeMethod :=
  ⟨.accrual,true,true,false,true,17000,5000,1500,800,false,true,true,[1],[1,2,3],
    400,450,⟨2028,12,31⟩,⟨2025,12,31⟩,365,100000⟩
theorem reserve_guarantee_and_discount :
    guaranteeCutoff811 lifeInterestMethod = ⟨2025,12,31⟩ ∧
    guaranteeCutoff811 {lifeInterestMethod with guaranteedBP := 400} = ⟨2028,12,31⟩ ∧
    accrueDiscount811 {lifeInterestMethod with originalIssueDiscount1273 := false} = 0 ∧
    uniqueLifeItems {lifeInterestMethod with deductionIDsIncludingIncreases := [2,1,2]} = false := by
  decide +kernel

structure GrossLifePremiums where
  current : Nat
  advance : Nat
  deposits : Nat
  fees : Nat
  assessments : Nat
  acquiredLiabilities : Nat
  policyholderReimbursementDueFromReinsurer : Nat
  ordinaryReturns : Nat
  indemnityReinsurance : Nat
  deriving Repr, FromJson, ToJson
def grossConsideration (x : GrossLifePremiums) :=
  x.current+x.advance+x.deposits+x.fees+x.assessments+x.acquiredLiabilities+
    x.policyholderReimbursementDueFromReinsurer
def returnedPremiums (x : GrossLifePremiums) := x.ordinaryReturns+x.indemnityReinsurance
def lifePremiums : GrossLifePremiums := ⟨1600000,110000,90000,20000,10000,60000,10000,25000,100000⟩
def premiumBookMatches (p : GrossLifePremiums) (b : Insurers.LifeBook) :=
  Insurers.accounting b && grossConsideration p == b.grossIncluding803bBeforeReinvested &&
    returnedPremiums p == b.returnsOtherThanOrdinaryDividendsAndIndemnityCosts
def grossLifeRows (x : GrossLifePremiums × Insurers.LifeBook) : List Finding :=
  let (p,b) := x
  let ok := premiumBookMatches p b
  let amount := amountIf ok
  [insuranceAmount ok ((Insurers.lifeGross b : Rat)/100) ++
     reviewIf (!ok) "Reconcile premium and reinsurance detail with the accrual ledger.",
   amount (Insurers.allConsideration b),amount (returnedPremiums p),centsIf ok (Insurers.release b),
   amount b.otherIncludibleIncome,amount (grossConsideration p),amount p.advance,amount p.deposits,
   amount p.fees,amount p.assessments,amount p.acquiredLiabilities,
   amount p.policyholderReimbursementDueFromReinsurer,amount (Insurers.returnedAsPremium b.benefits),
   amount (returnedPremiums p),
   instructionIf ok "Keep ordinary §808 policyholder dividends out of return premiums.",
   amount p.indemnityReinsurance]
end TaxLaw.CorporateEarningsLaw
