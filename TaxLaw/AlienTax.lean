import TaxLaw.BusinessConnection
import TaxLaw.RealtyHolding
namespace TaxLaw.International
open SourceReading Lean Markets

structure Lender where
  registeredAndDocumented : Bool
  forbiddenContingentPayment : Bool
  largestEffectiveShare : Fraction
  institutionOrdinaryLoanNotFederal : Bool
  cfcReceivedFromRelatedPerson : Bool
  restrictedCountry : Bool
  deriving Repr, ToJson, FromJson
def portfolio (q : Lender) (corporate : Bool) :=
  q.registeredAndDocumented && !q.forbiddenContingentPayment && !q.restrictedCountry &&
  q.largestEffectiveShare.valid && 10*q.largestEffectiveShare.owned < q.largestEffectiveShare.total &&
  !(corporate && (q.institutionOrdinaryLoanNotFederal || q.cfcReceivedFromRelatedPerson))
inductive NotConnected where
  | taxable | socialBenefit | portfolioTest (l : Lender)
  | existing8020 (activeForeign : Fraction)
  | deposit871i | exemptCentralOrForeignDividend | wagering871j
  | qualifyingAnnuity | interestRelatedDividend | shortGainDividend
  deriving Repr, ToJson, FromJson
def fdapBasis (corporate : Bool) (actualDays reportedUS : Nat) : NotConnected → Nat
  | .taxable => reportedUS
  | .socialBenefit => scaled reportedUS 85 100
  | .portfolioTest q => if portfolio q corporate then 0 else reportedUS
  | .existing8020 pct => reportedUS-weight reportedUS pct
  | .shortGainDividend => if !corporate && actualDays ≥ 183 then reportedUS else 0
  | .wagering871j | .qualifyingAnnuity => if corporate then reportedUS else 0
  | _ => 0
def capitalBasis (actualDays sourceGain allowedCurrentLoss : Nat) :=
  if actualDays ≥ 183 then sourceGain-allowedCurrentLoss else 0
def canReelectRental (valid : Bool) (yearAfterRevocation : Option Nat) (authorityApproves : Bool) :=
  valid && (authorityApproves || yearAfterRevocation.all (fun n => n ≥ 5))
structure Passive where
  classification : NotConnected
  usGross : Nat
  ordinaryRateBPAfterTreaty : Nat
  deriving Repr, ToJson, FromJson
def amountNEC (q : Passive) (corporate : Bool) (days : Nat) :=
  fdapBasis corporate days q.usGross q.classification
def taxNEC (q : Passive) (company : Bool) (actual : Nat) :=
  Withheld.cents (amountNEC q company actual) q.ordinaryRateBPAfterTreaty

structure Nonresident where
  factsExcludeSpecialRatesAndOtherTaxes : Bool
  actualDays : Nat
  gainsUSNonECI : Nat
  lossesUSNonECI : Nat
  passiveItem : Passive
  eciOrdinarySingleTaxable : Nat
def capital30 (n : Nonresident) := 30*capitalBasis n.actualDays n.gainsUSNonECI n.lossesUSNonECI
def taxesNR (r : Nonresident) :=
  let regular := TaxCode.Individual.C.line16Tax .single r.eciOrdinarySingleTaxable
  (regular,taxNEC r.passiveItem false r.actualDays,capital30 r)
def foreignPersonal : Article "US:871" :=
  ⟨direct Nonresident.factsExcludeSpecialRatesAndOtherTaxes taxesNR⟩
def foreignFlat : Article "US:881" :=
  ⟨direct (fun q : Passive => q.ordinaryRateBPAfterTreaty ≤ 3000) (fun q => taxNEC q true 0)⟩
theorem capital_nec_iff (n : Nonresident) :
    0 < capital30 n ↔ 183 ≤ n.actualDays ∧ n.lossesUSNonECI < n.gainsUSNonECI := by
  unfold capital30 capitalBasis; split <;> omega
theorem exact_tenth (v : Lender) (b : Bool)
    (h : 10*v.largestEffectiveShare.owned ≥ v.largestEffectiveShare.total) :
    portfolio v b = false := by simp [portfolio, Nat.not_lt.mpr h]
theorem new_rental_choice (k : Nat) :
    canReelectRental true (some k) false ↔ 5 ≤ k := by
  simp [canReelectRental]

-- Individual full-year residence in a specified possession takes
-- priority over this subpart even where §7701(b) fails.
inductive Possession where | guam | samoa | northernMarianas | puertoRico | virginIslands
  deriving DecidableEq, Repr, ToJson, FromJson
def fullAlien : Article "US:876" :=
  ⟨direct (fun x : Bool × Possession => x.1 && x.2 != .virginIslands)
       (fun x => (1,if x.2 == .puertoRico then 933 else 931))⟩
end TaxLaw.International
