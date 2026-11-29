import TaxLaw.Exchanges

namespace TaxLaw.Disposition
open SourceReading Lean

structure Sale where
  moneyReceived : Nat
  marketPropertyReceived : Nat
  reimbursementOfPurchaserTax : Nat
  purchasersPaymentOfSellerTax : Nat
  basis : Wealth.Basis
  lifeTermOrIncomeTrustInterest : Bool
  coveredTermBasisPart : Wealth.Basis
  entireInterestTransferred : Bool
  installmentOrSpecialRecognition : Bool

def realized (x : Sale) :=
  x.moneyReceived + x.marketPropertyReceived - x.reimbursementOfPurchaserTax + x.purchasersPaymentOfSellerTax

def termBasis (x : Sale) : Wealth.Basis :=
  if x.lifeTermOrIncomeTrustInterest && !x.entireInterestTransferred then
    ⟨x.basis.gain - x.coveredTermBasisPart.gain,x.basis.loss - x.coveredTermBasisPart.loss⟩ else x.basis

def validSale (x : Sale) :=
  x.reimbursementOfPurchaserTax ≤ x.moneyReceived+x.marketPropertyReceived &&
  x.coveredTermBasisPart.gain ≤ x.basis.gain && x.coveredTermBasisPart.loss ≤ x.basis.loss &&
  (termBasis x).loss ≤ (termBasis x).gain

def profitLoss (x : Sale) := Wealth.gainOrLoss (termBasis x) (realized x)
def recognized (x : Sale) := if x.installmentOrSpecialRecognition then none else some (profitLoss x)
def saleOutputs (x : Sale) := (realized x,profitLoss x,recognized x)

-- Prior basis under §§1014,1015,1041 federally, §§24914–24915
-- in the corporation statute. Allocate taxes under §164(d) or §24346.
def gains : Article "US:1001" := ⟨direct validSale saleOutputs⟩
def stateDisposition : Article "CA:24901" := ⟨direct validSale saleOutputs⟩
def stateRecognition : Article "CA:24902" := ⟨direct validSale recognized⟩

theorem sale_terms (x : Sale) (allRights : x.entireInterestTransferred) :
    termBasis x = x.basis := by simp [termBasis,allRights]

theorem reimbursement (x : Sale) (n : Nat) :
    realized {x with
      moneyReceived := x.moneyReceived+n,
      reimbursementOfPurchaserTax := x.reimbursementOfPurchaserTax+n} = realized x := by
  unfold realized; dsimp; omega

theorem combined_value (x : Economics) :
    Wealth.gainOrLoss ⟨x.allocatedBasisPlusCash,x.allocatedBasisPlusCash⟩
      (x.replacementValue+x.netBoot) = (compute x true).realized := by
  simp only [Wealth.gainOrLoss,compute]; omega

structure Adjusted where
  gain : Nat
  loss : Nat
  adjustments : Int
  saleAllowsCharity : Bool
  amount : Nat
  fmv : Nat

def adjustedValues (x : Adjusted) : Rat × Int :=
  let g := (x.gain:Int)+x.adjustments
  (if x.saleAllowsCharity then (g:Rat)*x.amount/x.fmv else (g:Rat),(x.loss:Int)+x.adjustments)

def basisRule := direct (fun x : Adjusted => !x.saleAllowsCharity || (x.fmv > 0 && x.amount ≤ x.fmv))
  adjustedValues

def adjusted : Article "US:1011" := ⟨basisRule⟩
def stateAdjusted : Article "CA:24911" := ⟨basisRule⟩

theorem bargain_loss (x : Adjusted) : (adjustedValues x).2 = (x.loss:Int)+x.adjustments := rfl

structure Securities where
  specifiedDispositionAfterApplicable6045g : Bool
  averageOtherwisePermitted : Bool
  ricOrNomineeElection : Bool
  dividendPlanOfIdenticalStock : Bool
  acquired : Nat
  planElection : Bool
  planTransferAdjustedPriorBasis : Option Int

structure Account where
  accountByAccount : Bool
  split2012 : Bool
  treatCoveredEvenIfOlder : Bool
  useRICMethodsInPlan : Bool
  averageOnAllPlanStock : Bool
  costOnTransfer : Option Int

def conventions (x : Securities) : Account :=
  let plan := x.dividendPlanOfIdenticalStock
  let combine := x.ricOrNomineeElection || (plan && x.planElection)
  let modern := plan && x.acquired ≥ 20120101
  ⟨x.specifiedDispositionAfterApplicable6045g,(plan || x.averageOtherwisePermitted) && !combine,
    combine,modern,plan && x.planElection,if modern then x.planTransferAdjustedPriorBasis else none⟩

structure Price where
  cost : Nat
  buyerOwnRealPropertyTax : Nat
  controllingBasis : Option Nat

def price (p : Price) := p.controllingBasis.getD (p.cost-p.buyerOwnRealPropertyTax)

def costBasis : Article "US:1012" := ⟨direct (fun _ : Price × Option Securities => true)
  (fun x => (price x.1, x.2.map conventions))⟩
def caCost : Article "CA:24912" := ⟨direct (fun _ => true) price⟩

theorem plan_election (x : Securities) (p : x.dividendPlanOfIdenticalStock) (e : x.planElection) :
    (conventions x).split2012 = false ∧ (conventions x).averageOnAllPlanStock = true := by
  simp [conventions,p,e]

def inventoryRule := direct (fun x : Bool × Nat => x.1) (·.2)
def lastValue : Article "US:1013" := ⟨inventoryRule⟩
def caLastValue : Article "CA:24913" := ⟨inventoryRule⟩
structure LeaseEnding where
  realLessorAtTermination : Bool
  attributableToLesseeImprovements : Nat
  ofWhichRent : Nat

def lessorExclusion (l : LeaseEnding) := l.attributableToLesseeImprovements - l.ofWhichRent
def nonRent : Article "US:109" := ⟨direct LeaseEnding.realLessorAtTermination lessorExclusion⟩
def stateNonRent : Article "CA:24309" := ⟨nonRent.rule⟩
def improvement : Article "US:1019" := ⟨direct (fun x : Bool × Nat => x.1) (·.2)⟩
def caImprovement : Article "CA:24919" := ⟨direct (fun _ : Nat × Nat => true)
  (fun baseAndPre1942Inclusion => baseAndPre1942Inclusion.1+baseAndPre1942Inclusion.2)⟩
def annuityBasis : Article "US:1021" := ⟨direct (fun _ : Int => true) Int.toNat⟩
def references : Article "US:1023" := ⟨direct (fun _ : Bool => true)
  (fun distribution => if distribution then "301(c)(2)" else "46 USC ch. 533")⟩
def caDealerMark : Article "CA:24905.5" := ⟨direct (fun s : Nat => s ≥ 19970101)
  (fun _ => "apply amendments to §988 by §13223, PL 103-66")⟩

inductive PriorAct where | act1932 | act1934 | act1939 | state1954
  deriving DecidableEq

structure FormerBasis where
  fromAct : PriorAct
  subsection113orStateCode : Nat
  startAcquisitionYear : Nat
  acquired : Nat
  prescribed : Nat

def former (ca : Bool) (x : FormerBasis) :=
  let k := x.subsection113orStateCode
  x.acquired > 19130228 && match x.fromAct with
    | .act1932 => x.startAcquisitionYear < 19340101 && [6,7,9].contains k
    | .act1934 => x.startAcquisitionYear < 19360101 && [6,7,8].contains k
    | .act1939 => !ca && [6,7,8,13,15,18,19,23].contains k
    | .state1954 => ca && [17747,17751,17755,17756,17757,17758,17788].contains k

def historic : Article "US:1052" := ⟨direct (former false) FormerBasis.prescribed⟩
def caHistoric : Article "CA:18039" := ⟨direct (former true) FormerBasis.prescribed⟩

-- March 1 valuation reflects underlying assets where corporate stock.
def marchValue : Article "US:1053" := ⟨direct (fun x : Nat × Nat × Nat => x.1 < 19130301)
  (fun x => max x.2.1 x.2.2)⟩
def fannie : Article "US:1054" := ⟨direct (fun x : Bool × Nat × Nat => x.1)
  (fun x => x.2.1-x.2.2)⟩

end TaxLaw.Disposition
