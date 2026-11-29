import TaxLaw.IncomePastTheFiduciary
namespace TaxLaw.FiduciaryLaw
open Lean
/-- Treas. Reg. §1.663(b)-1. Designation covers a portion of
    eligible payments. Remove any earlier election from the current
    year cap. Day is an ordinal within the following taxable year. -/
structure NextDistribution where
  trustIncome643b : Nat
  netDistributable : Nat
  paidCreditedRequiredGross : Nat
  electedBackOneYear : Nat
  nextPaid : Nat
  nextDay : Nat
  properPaymentOrCredit : Bool
  timelyFederalElection : Bool
  designated : Nat
  deriving Repr, ToJson, FromJson

structure Choice65 where
  maximum : Nat
  federalToPrior : Nat
  californiaToPrior : Nat
  remainsNextYear : Nat
  separateStateChoice : Bool
  deriving Repr, ToJson, DecidableEq

def maxPayment (x : NextDistribution) :=
   min x.nextPaid (max x.netDistributable x.trustIncome643b -
                      (x.paidCreditedRequiredGross-x.electedBackOneYear))

def testPayment (x : NextDistribution) : Option Choice65 :=
  let allowed := if TrustIncome.elected x.nextDay x.properPaymentOrCredit then maxPayment x else 0
  let moved := if x.timelyFederalElection then x.designated else 0
  if x.electedBackOneYear>x.paidCreditedRequiredGross || moved>allowed then none
  else some ⟨allowed,moved,moved,x.nextPaid-moved,false⟩

def ToPrior (x : NextDistribution) (v : Choice65) :=
  x.electedBackOneYear ≤ x.paidCreditedRequiredGross ∧
  ((1≤x.nextDay ∧ x.nextDay≤65 ∧ x.properPaymentOrCredit →
        v.maximum=min x.nextPaid (max x.trustIncome643b x.netDistributable
                                    + x.electedBackOneYear - x.paidCreditedRequiredGross)) ∧
   (x.nextDay=0 ∨ x.nextDay>65 ∨ ¬x.properPaymentOrCredit → v.maximum=0)) ∧
  v.federalToPrior ≤ v.maximum ∧
  (x.timelyFederalElection → v.federalToPrior=x.designated) ∧
  (¬x.timelyFederalElection → v.federalToPrior=0) ∧
  v.federalToPrior=v.californiaToPrior ∧
  v.californiaToPrior+v.remainsNextYear=x.nextPaid ∧ ¬v.separateStateChoice

theorem limit_for_both_years (x : NextDistribution) (v : Choice65) :
    testPayment x=some v ↔ ToPrior x v := by
  cases v
  simp only [testPayment,ToPrior,TrustIncome.elected,maxPayment,Bool.and_eq_true,
              Bool.or_eq_true,decide_eq_true_eq]
  split <;> split <;> split <;> simp_all <;> grind

def regulatoryElection : NextDistribution :=
 ⟨1000,800,1150,550,450,17,true,true,400⟩

theorem example_663b :
    testPayment regulatoryElection=some ⟨400,400,400,50,false⟩ ∧
    testPayment {regulatoryElection with designated:=401}=none := by decide +kernel

/-- Ignore a request for a separate California choice. Independent
    shares control DNI, not tax brackets or returns. -/
structure SharesForDNI where
  distinctBeneficiaries : Nat
  independentUnderRegulation : Bool
  oneEstateOrTrustApplying661And662 : Bool
  deriving Repr, ToJson, FromJson

def independentForBoth (s : SharesForDNI) :=
  let must := s.distinctBeneficiaries>1 && s.independentUnderRegulation && s.oneEstateOrTrustApplying661And662
  (must,must,false)

theorem no_new_state_election (x : SharesForDNI) (v : Bool × Bool × Bool) :
    some (independentForBoth x)=some v ↔
      (v.1 ↔ x.distinctBeneficiaries≥2 ∧ x.independentUnderRegulation ∧
               x.oneEstateOrTrustApplying661And662) ∧ (v.2.1 ↔ v.1) ∧ ¬v.2.2 := by
  obtain ⟨f,c,e⟩ := v
  simp [independentForBoth];grind
end TaxLaw.FiduciaryLaw
