import TaxLaw.FiduciaryIncome

namespace TaxLaw.Listed
open SourceReading Lean

inductive Jurisdiction where
  | usPerson | usCorporation | caPerson | caCorporation
  deriving DecidableEq, Repr, FromJson, ToJson

def inState : Jurisdiction → Bool
  | .caPerson | .caCorporation => true
  | _ => false

/-- Qualified dividend here means eligible for the corresponding
    corporate deduction (§243 or §24402), not a §1(h)(11) dividend. -/
def creditedCapitalCents (j : Jurisdiction) (deductibleDividends exemptInterest : Nat) :=
  (if inState j then 70 else 50) * deductibleDividends + 100 * exemptInterest

structure Ledger where
  capital : Nat
  gain : Nat
  ordinary : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

def Ledger.sum (s : Ledger) := s.capital + s.gain + s.ordinary

def charge (s : Ledger) (n : Nat) (ok : Bool) : Ledger :=
  if ok then
    ⟨min n s.capital,min (n-s.capital) s.gain,min (n-s.capital-s.gain) s.ordinary⟩
  else
    ⟨min (n-s.ordinary-s.gain) s.capital,min (n-s.ordinary) s.gain,min n s.ordinary⟩

theorem draws_once (s : Ledger) (n : Nat) (ok : Bool) :
    let d := charge s n ok
    d.sum = min n s.sum ∧ d.capital ≤ s.capital ∧ d.gain ≤ s.gain ∧ d.ordinary ≤ s.ordinary := by
  simp only [charge,Ledger.sum]; split <;> dsimp <;> omega

structure Fund where
  balances : Ledger
  draw : Nat
  validAgreementAndQualifiedVesselAcquisition : Bool
  -- All taxable nonqualified deposits produced tax benefits. Amounts
  -- from the capital account are separately accounted for.
  noPrincipalPaymentOtherReliefOrOffset : Bool
  oneH : Bool
  highestApplicableRateBP : Nat

def established (f : Fund) :=
  f.noPrincipalPaymentOtherReliefOrOffset && f.draw ≤ f.balances.sum &&
    (f.validAgreementAndQualifiedVesselAcquisition || f.draw ≤ f.balances.gain+f.balances.ordinary)

structure Withdrawal where
  debited : Ledger
  reduceAssetBasis : Nat
  specialTaxBeforeInterest : Nat
  deriving DecidableEq

def take (j : Jurisdiction) (f : Fund) (qualified : Bool) : Withdrawal :=
  let b := charge f.balances f.draw qualified
  let r := f.highestApplicableRateBP
  let g := if j == .usPerson && f.oneH then min 2000 r else r
  if qualified then ⟨b,b.gain+b.ordinary,0⟩
  else ⟨b,0,(b.gain*g + b.ordinary*r + 5000)/10000⟩

def withdrawalRule (j : Jurisdiction) :=
  checked established Fund.validAgreementAndQualifiedVesselAcquisition
    (fun f => take j f false) (fun f => take j f true)
    (fun f => take j f f.validAgreementAndQualifiedVesselAcquisition)
    (by intro f _; cases f.validAgreementAndQualifiedVesselAcquisition <;> rfl)

def vesselUS : Article "US:7518" :=
  ⟨direct (fun f : Fund × Bool => established f.1)
    (fun f => take (if f.2 then .usCorporation else .usPerson) f.1
       f.1.validAgreementAndQualifiedVesselAcquisition)⟩
def vesselPerson : Article "CA:17088.3" := ⟨withdrawalRule .caPerson⟩
def vesselFirm : Article "CA:24272.5" := ⟨withdrawalRule .caCorporation⟩

theorem opposite_orders :
    let f := Fund.mk ⟨8000,3000,4000⟩ 6000 true true true 3700
    (take .usPerson f true).reduceAssetBasis = 0 ∧
    (take .usPerson f false).specialTaxBeforeInterest = 1880 ∧
    (take .caPerson {f with highestApplicableRateBP := 1230} false).specialTaxBeforeInterest = 738 ∧
    creditedCapitalCents .usCorporation 1000 0 = 50000 ∧
    creditedCapitalCents .caCorporation 1000 0 = 70000 :=
  by decide +kernel

end TaxLaw.Listed
