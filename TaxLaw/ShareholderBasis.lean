import TaxLaw.ConversionReturn

namespace TaxLaw.SmallFirm
open Lean SourceReading

/-- Single cash distribution. AAA is its allocable positive amount
    after required adjustments. No previously taxed income. -/
structure Distribution where
  aaa : Nat
  availableEP : Nat
  money : Nat
  validDividendFirstElection : Bool
  deriving Repr, FromJson, ToJson

def epLayer (x : Distribution) :=
  min x.availableEP (x.money-(if x.validDividendFirstElection then 0 else x.aaa))
def payout (x : Distribution) : Nat × Nat × Nat :=
  (epLayer x, x.money-epLayer x, x.aaa-(x.money-epLayer x))

def payment : Article "US:1368" := ⟨direct (fun _ => true) payout⟩

theorem layers (x : Distribution) :
    (payout x).1+(payout x).2.1 = x.money ∧ (payout x).1 ≤ x.availableEP := by
  simp only [payout,epLayer]; omega

/-- One personally funded written note. Basis reductions under
    standard ordering. Dollar amounts at shareholder level,
    no special charitable difference or multiple tranches. -/
structure Basis where
  paidInOrOpening : Nat
  debtFace : Nat
  debtBasis : Nat
  increases : Nat
  distribution : Distribution
  noteRepaid : Nat
  nondeductible : Nat
  eligibleLossesAndCarry : Nat
  deriving Repr, FromJson, ToJson

def restored (x : Basis) :=
  min (x.debtFace-x.debtBasis)
    (x.increases-(payout x.distribution).2.1-x.nondeductible-x.eligibleLossesAndCarry)

structure Movement where
  dividend : Nat
  distributionCapitalGain : Nat
  debtRestored : Nat
  repaymentGain : Nat
  basisAllowed : Nat
  heldOver : Nat
  closingStock : Nat
  closingLoanBasis : Nat
  deriving Repr, DecidableEq, ToJson

def position (x : Basis) :=
  let q := payout x.distribution
  let restoredToNote := restored x
  let cost := x.debtBasis+restoredToNote
  let recovered := DRD.ratio cost x.debtFace x.noteRepaid
  let m := PassThrough.basis (x.paidInOrOpening+x.increases-restoredToNote)
    (cost-recovered) q.2.1 x.nondeductible x.eligibleLossesAndCarry
  Movement.mk q.1 m.capitalGain restoredToNote (x.noteRepaid-recovered)
    m.deductibleByBasis m.suspended m.endingStock m.endingDebt

def validBasis (x : Basis) := x.debtBasis ≤ x.debtFace && x.noteRepaid ≤ x.debtFace
def adjustments : Article "US:1367" := ⟨direct validBasis position⟩

def inherited : Article "CA:23804" :=
  ⟨direct (fun x : Nat × Nat × Nat => x.1 ≥ 19970101) (fun x => x.2.1-x.2.2)⟩

theorem restore_first (x : Basis) (k : x.debtBasis ≤ x.debtFace) :
    x.debtBasis+restored x ≤ x.debtFace ∧
      (restored x > 0 → (payout x.distribution).2.1+x.nondeductible+x.eligibleLossesAndCarry ≤ x.increases) := by
  unfold restored; omega

theorem separate_lots (x : Basis) :
    let m := position x
    m.heldOver+m.basisAllowed = x.eligibleLossesAndCarry ∧
      m.distributionCapitalGain = (payout x.distribution).2.1 - (x.paidInOrOpening+x.increases) := by
  simp only [position,PassThrough.basis,restored]; omega

structure Member where
  ordinary : Basis
  section1041 : Bool
  endOfTransition : Bool
  stockThen : Nat
  dissolvedTrustOrEstateFinalPeriod : Bool
  applicableYearForOwner : Nat
  caTrustFinalYear : Nat

def carry (ca : Bool) (x : Member) :=
  let m := position x.ordinary
  let release := if x.endOfTransition then min m.heldOver x.stockThen else 0
  (if ca && x.dissolvedTrustOrEstateFinalPeriod then x.caTrustFinalYear else x.applicableYearForOwner,
   m,x.section1041,release,x.stockThen-release)

def beneficiary (ca : Bool) := direct (fun q => validBasis q.ordinary) (carry ca)
def items : Article "US:1366" := ⟨beneficiary false⟩
def localItems : Article "CA:23802.5" := ⟨beneficiary true⟩

def stockAndDebt (x : Basis) : Except String Movement := do
  if !validBasis x then throw "Only a single genuine direct loan at par with established basis and ordering"
  return position x

def creditNote (extra : Nat) (election := false) : Basis :=
  ⟨5000,50000,10000,extra,⟨7000,15000,16000,election⟩,25000,1000,25000⟩

theorem recourse :
    (position (creditNote 0)).distributionCapitalGain = 2000 ∧
    (position (creditNote 0)).heldOver = 21000 ∧
    (position (creditNote 73000)).repaymentGain = 0 := by decide +kernel

end TaxLaw.SmallFirm
