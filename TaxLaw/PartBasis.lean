import TaxLaw.AlienPresence

namespace TaxLaw.Conform
open SourceReading

inductive System where | subtitleA | part10 | part11
  deriving DecidableEq

structure BasisFacts where
  provisionOrPriorEquivalent : System
  basisFromTransferorInWholeOrPart : Bool
  basisFromOwnersOtherPropertyInWholeOrPart : Bool
  disposed : Bool
  someGainOrLossNotRecognized : Bool

def transferredBasis (j : System) (b : BasisFacts) :=
  b.provisionOrPriorEquivalent == j && b.basisFromTransferorInWholeOrPart
def exchangedBasis (j : System) (b : BasisFacts) :=
  b.provisionOrPriorEquivalent == j && b.basisFromOwnersOtherPropertyInWholeOrPart
def substitutedBasis (j : System) (b : BasisFacts) := transferredBasis j b || exchangedBasis j b
def nonrecognition (j : System) (b : BasisFacts) :=
  b.provisionOrPriorEquivalent == j && b.disposed && b.someGainOrLossNotRecognized

def probed (f : System → BasisFacts → Bool) (j : System) :=
  direct (fun b => b.provisionOrPriorEquivalent == j) (f j)

def substituted : Article "CA:17020.1" := ⟨probed substitutedBasis .part10⟩
def transferred : Article "CA:17020.2" := ⟨probed transferredBasis .part10⟩
def exchanged : Article "CA:17020.3" := ⟨probed exchangedBasis .part10⟩
def noRecognition : Article "CA:17020.4" := ⟨probed nonrecognition .part10⟩
def companySubstituted : Article "CA:23045.1" := ⟨probed substitutedBasis .part11⟩
def companyTransferred : Article "CA:23045.2" := ⟨probed transferredBasis .part11⟩
def companyExchanged : Article "CA:23045.3" := ⟨probed exchangedBasis .part11⟩
def companyNonrecognition : Article "CA:23045.4" := ⟨probed nonrecognition .part11⟩

theorem substitutions (j : System) (f : BasisFacts) :
    substitutedBasis j f = true ↔ f.provisionOrPriorEquivalent = j ∧
    (f.basisFromTransferorInWholeOrPart = true ∨ f.basisFromOwnersOtherPropertyInWholeOrPart = true) := by
  simp [substitutedBasis,transferredBasis,exchangedBasis]; grind

def nonrecourseValue (market debt : Nat) := max market debt

def valueFloor : Article "CA:17020.5" :=
  ⟨direct (fun forGain : Bool × Nat × Nat => forGain.1)
          (fun x => nonrecourseValue x.2.1 x.2.2)⟩
def companyValueFloor : Article "CA:23043.5" := ⟨valueFloor.rule⟩

theorem below_debt (market debt : Nat) :
    debt ≤ nonrecourseValue market debt ∧
      (nonrecourseValue market debt ≠ market ↔ market < debt) := by unfold nonrecourseValue; omega

structure Motor where
  vehicleOrTrailer : Bool
  personallyLiable : Nat
  eligiblePledgedInterestNetFMV : Nat
  amountBorrowed : Nat
  certifiedIntendedBusinessBps : Nat
  separateSignedUnderPerjury : Bool
  clearOwnershipDisclosure : Bool
  knowsCertificationFalse : Bool
  rentLinkedToDispositionOrEquivalentDealerResale : Bool
  otherwiseLease : Bool

def coveredMotor (v : Motor) :=
  v.vehicleOrTrailer && v.personallyLiable+v.eligiblePledgedInterestNetFMV ≥ v.amountBorrowed &&
    v.certifiedIntendedBusinessBps > 5000 && v.separateSignedUnderPerjury &&
    v.clearOwnershipDisclosure && !v.knowsCertificationFalse &&
    v.rentLinkedToDispositionOrEquivalentDealerResale

def operatingAgreement : Article "CA:17020.11" :=
  ⟨direct coveredMotor (fun x => (x.otherwiseLease,"lessee not owner during term"))⟩

inductive EmploymentRule where
  | abc (shownIndependentControlContractAndFact outsideUsualBusiness establishedTrade : Bool)
  | other (established : Option Bool)

structure Employee where
  compensatedService : Bool
  classification : EmploymentRule
  fullTimeLifeSalesAndFICA : Bool
  specifiedInsuranceOrBenefitPlan : Bool

def laborTest (e : Employee) :=
  if e.fullTimeLifeSalesAndFICA && e.specifiedInsuranceOrBenefitPlan then some true
  else match e.classification with
  | .abc a b c => if e.compensatedService then some (!(a && b && c)) else none
  | .other r => r

def employee : Article "CA:17020.12" := ⟨direct (fun _ => true) laborTest⟩
def companyEmployee : Article "CA:23045.6" := ⟨employee.rule⟩

theorem all_three (a b c : Bool) :
    laborTest ⟨true,.abc a b c,false,false⟩ = some false ↔
      a = true ∧ b = true ∧ c = true := by simp [laborTest,and_assoc]

def churchRule (part : Nat) :=
  direct (fun otherwise : Bool × Bool × Bool => otherwise.1 && (otherwise.2.1 || otherwise.2.2))
    (fun _ => (part,"individual members or votes alone do not disqualify an association of churches"))
def churches : Article "CA:17020.15" := ⟨churchRule 10⟩
def companyChurches : Article "CA:23046.5" := ⟨churchRule 11⟩

end TaxLaw.Conform
