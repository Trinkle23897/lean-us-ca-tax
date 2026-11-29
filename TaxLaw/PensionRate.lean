import TaxLaw.AssessorsGrants
namespace TaxLaw.Allot
open SourceReading Procedure Merchants Lean
inductive Use where
  | bondGO | acquisitionImprovementBondTwoThirds | specifiedWater | leasePurchase | pension
  | paramedicLibraryZoo | indebted5544_2 | other
  deriving DecidableEq,Repr,ToJson,FromJson
structure Charter where
  firePoliceRetirementInCharter : Bool
  unlimitedCPI : Bool
  closedToNew : Bool
  lostCOLACaseBefore1985 : Bool
  postJuly1985VoteYes : Nat
  eligibleVotesCast : Nat
  dedicatedProceeds : Nat
  allObligations : Nat
  deriving Repr,ToJson,FromJson
structure Levy where
  fiscal : Nat
  levyDate : Date
  voterApproval : Date
  need : Use
  proposed : Nat
  prior1982 : Nat
  prior1983 : Nat
  prior1984 : Nat
  exceedsOnlyAsNecessaryToPay : Bool
  cuttingWaterPrices : Bool
  charter : Option Charter
  increaseOrExtend : Bool
  deriving Repr,ToJson,FromJson
def lawfulPurpose (s : Levy) :=
  let older := decide (s.voterApproval.stamp < 19780701)
  match s.need with
  | .bondGO | .specifiedWater => older
  | .acquisitionImprovementBondTwoThirds => decide (s.voterApproval.stamp > 19860604)
  | .leasePurchase | .paramedicLibraryZoo | .indebted5544_2 => older && s.prior1982 > 0
  | .pension => older && (s.prior1982 > 0 || s.prior1983 > 0)
  | .other => false
def higher (s : Levy) :=
  s.exceedsOnlyAsNecessaryToPay &&
  [Use.bondGO,.acquisitionImprovementBondTwoThirds,.specifiedWater,.leasePurchase].contains s.need
def ordinaryRate (s : Levy) := lawfulPurpose s &&
  (s.proposed ≤ max s.prior1982 s.prior1983 || higher s) &&
  (!s.cuttingWaterPrices || s.proposed ≤ s.prior1984)
def firePolice (s : Levy) (p : Charter) :=
  s.need == .pension && s.voterApproval.stamp < 19780701 && s.prior1983 == 0 &&
  s.levyDate.stamp ≤ 20340630 && p.firePoliceRetirementInCharter && p.unlimitedCPI &&
  p.closedToNew && p.lostCOLACaseBefore1985 && p.eligibleVotesCast > 0 &&
  p.postJuly1985VoteYes ≤ p.eligibleVotesCast && 5*p.postJuly1985VoteYes ≥ 3*p.eligibleVotesCast &&
  4*p.dedicatedProceeds ≤ 3*p.allObligations
theorem cannot_exceed (s : Levy) (p : Charter) (underC : firePolice s p) :
    s.levyDate.stamp ≤ 20340630 ∧ 4*p.dedicatedProceeds ≤ 3*p.allObligations := by
  simp [firePolice] at underC
  grind
structure RateOK where
  ordinaryHere : Bool
  charterHere : Bool
  auditorPriorVerificationRequired : Bool
  auditorMustRejectExcess : Bool
  deriving Repr,DecidableEq,ToJson
def checkRate (s : Levy) : RateOK :=
  let granted := s.charter.any (firePolice s)
  let audit := s.need == .pension && s.increaseOrExtend && s.levyDate.stamp ≥ 20120101
  ⟨ordinaryRate s,granted,audit,audit && !ordinaryRate s && !granted⟩
def excess (fiscal : Nat) (bellPension : Bool) (tooMuch unableRefund : Nat) :=
  let paid := if bellPension && 2007 ≤ fiscal && fiscal ≤ 2009 then tooMuch-unableRefund else 0
  (paid,tooMuch-paid)
def specialLevy : Article "CA:96.31" :=
  ⟨direct (fun q : Levy × Bool × Nat × Nat => q.1.fiscal ≥ 1985)
     (fun (s,bell,amount,unlocated2011) => (checkRate s,
       excess s.fiscal (bell && s.need == Use.pension) amount unlocated2011,
       "Rejected extension if over limit. Ordinary excess goes to elementary, high and unified school districts by daily attendance."))⟩
def levyEarlier : Article "CA:96.3" :=
  ⟨direct (fun eligibleNonbondedFyExcess : Bool × Nat × Nat =>
    eligibleNonbondedFyExcess.1 && (eligibleNonbondedFyExcess.2.1==1983 || eligibleNonbondedFyExcess.2.1==1984))
    (fun q => excess q.2.1 false q.2.2 0)⟩
def pension (s : Levy) : Except String RateOK := do
  if s.fiscal < 1985 || !s.levyDate.valid || !s.voterApproval.valid ||
    s.voterApproval.stamp > s.levyDate.stamp ||
    s.fiscal != (s.levyDate.year - if s.levyDate.month < 7 then 1 else 0) then
    throw "Verify §93(a), purpose, approval, any charter criteria and amounts in consistent units."
  return checkRate s
def charterOnly (amount : Nat) : Levy :=
  ⟨2025,⟨2025,9,3⟩,⟨1975,11,9⟩,.pension,5,0,0,0,false,false,
    some ⟨true,true,true,true,6000,10000,amount,900000⟩,true⟩
end TaxLaw.Allot
