import TaxLaw.RedemptionReturn

namespace TaxLaw.Payout
open Lean SourceReading

structure CompanyValue where
  included : Nat
  spouseJointValue : Nat
  whole : Nat
  deriving Repr, FromJson, ToJson

def mergeable (v : CompanyValue) := decide (5*(v.included+v.spouseJointValue) ≥ v.whole)

structure Executor where
  redeemedCompany : CompanyValue
  additionalCompanies : List CompanyValue
  estate : Nat
  deductions2053and2054 : Nat
  deathTaxesIncludingInterest : Nat
  deductibleFuneralAndAdministration : Nat
  alreadyCounted : Nat
  reducesThisInterest : Nat
  amountDistributed : Nat
  /-- Ordinal days after death or the corresponding GST transfer. -/
  distributedDay : Nat
  normalEstateAssessmentDeadlineDay : Nat
  finalAfterTimelyCourtPetitionDay : Option Nat
  valid6166InstallmentDeadlineDay : Option Nat
  fourthAnniversaryDay : Nat
  unpaidImmediatelyBefore : Nat
  paidFollowingYear : Nat
  /-- Includes identification of a successor lot by reference
      basis, a qualifying GST transfer, and adjustment of dates. -/
  qualifyingRedemptionAfterDeathConfirmed : Bool
  deriving Repr, FromJson, ToJson

def concentration (x : Executor) :=
  x.redeemedCompany.included + if mergeable x.redeemedCompany
    then ((x.additionalCompanies.filter mergeable).map CompanyValue.included).sum else 0

def close (x : Executor) :=
  max (x.normalEstateAssessmentDeadlineDay+90)
    (max ((x.finalAfterTimelyCourtPetitionDay.map (·+60)).getD 0)
         (x.valid6166InstallmentDeadlineDay.getD 0))

def residual (x : Executor) :=
  min x.reducesThisInterest (x.deathTaxesIncludingInterest+x.deductibleFuneralAndAdministration-x.alreadyCounted)

def afterDeath (x : Executor) :=
  let openCharge := if x.distributedDay > x.fourthAnniversaryDay
    then min (residual x) (min x.unpaidImmediatelyBefore x.paidFollowingYear)
    else residual x
  if x.distributedDay ≤ close x && 20*concentration x > 7*(x.estate-x.deductions2053and2054)
    then min x.amountDistributed openCharge else 0

def permissible (x : Executor) :=
  let all := x.redeemedCompany :: x.additionalCompanies
  x.qualifyingRedemptionAfterDeathConfirmed && x.redeemedCompany.included > 0 &&
  all.all (fun p => p.whole > 0 && p.included+p.spouseJointValue ≤ p.whole) &&
  (all.map CompanyValue.included).sum ≤ x.estate && x.deductions2053and2054 ≤ x.estate

def deathTaxes : Article "US:303" := ⟨direct permissible afterDeath⟩

theorem later (e : Executor) (h : e.distributedDay > e.fourthAnniversaryDay) :
    afterDeath e ≤ min e.unpaidImmediatelyBefore e.paidFollowingYear := by
  simp only [afterDeath,h,↓reduceIte]; split <;> omega

theorem exactly_thirty_five (e : Executor)
    (all : 20*concentration e = 7*(e.estate-e.deductions2053and2054)) :
    afterDeath e = 0 := by simp [afterDeath,all]

structure Treatment where
  numerator : Nat
  adjustedEstate : Nat
  lastDay : Nat
  asExchange303 : Nat
  leftFor302 : Nat
  deriving Repr, ToJson, DecidableEq

def estateRedemption (e : Executor) : Except String Treatment := do
  if !permissible e then throw "Review estate values, adjusted gross estate, related interests and legal deadlines"
  let t := afterDeath e
  return ⟨concentration e,e.estate-e.deductions2053and2054,close e,t,e.amountDistributed-t⟩

def testEstate (one : Nat) (day := 1461) : Executor :=
  ⟨⟨1900000,100000,10000000⟩,[⟨1600000+one,0,7000000⟩],11000000,1000000,
   290000,30000,20000,290000,300000,day,1378,none,some 2000,1461,150000,100000,true⟩

/-- §304(b)(1) for the §302 test, (c)(3) for common control.
    Denominators positive. Ignore ownership of the entity itself
    where required. Value fractions are never rounded to percentages. -/
def companyLink (for302 incoming : Bool) (u v : Nat) : Nat × Nat :=
  if !for302 && 20*u < v then (0,1)
  else if !incoming || (!for302 && 2*u < v) then (u,v) else (1,1)

def control304 (s : DRD.Stake) := s.voteBP ≥ 5000 || s.valueBP ≥ 5000

structure RelatedSale where
  issuerControlsAcquirer : DRD.Stake
  sellersControlIssuer : DRD.Stake
  sellersControlAcquirer : DRD.Stake
  subjectAfterLoanExceptions : Nat
  qualifiesExchangeTestingIssuer : Bool
  foreignAcquirer : Bool
  eligibleBuyerEP : Nat
  dividendsBeforeForeignRestriction : Nat
  neitherTaxedNorCFCEarnings : Nat
  eligibleIssuerEP : Nat
  acquisitionStamp : Nat

def noAcquirerEP (ca : Bool) (x : RelatedSale) :=
  (!ca || x.acquisitionStamp ≥ 20150101) && x.foreignAcquirer &&
    2*x.neitherTaxedNorCFCEarnings > x.dividendsBeforeForeignRestriction

inductive RelatedResult where
  | independent
  | exchange (redeemsIssuer : Bool)
  | distribution (redeemsIssuer : Bool) (buyerDividend issuerDividend residual : Nat)

def related (ca : Bool) (x : RelatedSale) : RelatedResult :=
  let subsidiary := control304 x.issuerControlsAcquirer
  if !subsidiary && !(control304 x.sellersControlIssuer && control304 x.sellersControlAcquirer) then .independent
  else if x.qualifiesExchangeTestingIssuer then .exchange subsidiary
  else
    let buyer := if noAcquirerEP ca x then 0 else min x.subjectAfterLoanExceptions x.eligibleBuyerEP
    let left := x.subjectAfterLoanExceptions-buyer
    let issuer := min x.eligibleIssuerEP left
    .distribution subsidiary buyer issuer (left-issuer)

def relatedBuy : Article "US:304" := ⟨direct (fun _ => true) (related false)⟩
def relatedDate : Article "CA:24454" := ⟨direct (fun _ => true) (related true)⟩

theorem buyer_then_issuer (ca : Bool) (x : RelatedSale) (s : Bool) (a b n : Nat)
    (out : related ca x = .distribution s a b n) : a+b+n = x.subjectAfterLoanExceptions := by
  simp only [related] at out
  split at out
  · contradiction
  split at out
  · contradiction
  simp only [RelatedResult.distribution.injEq] at out
  split at out <;> omega

end TaxLaw.Payout
