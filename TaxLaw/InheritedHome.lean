import TaxLaw.Reconstruction

namespace TaxLaw.Replacement
open California SourceReading

-- Distinguish a voluntary transaction from a death transfer (the
-- death date controls). Single eligible transferor and appraisal unit.
-- For a pooling election apply the cap to each transferor separately
-- and apportion within the appraisal unit, never cherry-pick its parts.
structure Before19 where
  transferred : Date
  claimantAcquired : Date
  claim : Realty.Claim
  eligibleRealtyAndCertifications : Bool
  fromGrandparent : Bool
  oldStepInLawTestMet : Bool
  lienYear : Nat
  fosterHomeGoingBackToBirthParent : Bool
  grandchildGotParentResidence : Bool
  excluded62fOr65bAndNotOriginal : Bool
  priorChargedToTransferor : Nat
  grandfatheredGrandchildDebit : Nat
  fullCashBefore : Nat
  allocatedToUnit : Nat
  transferPrecedesFire : Bool

def grandOK (x : Before19) :=
  match x.claim.parties with
  | .grandparent .. =>
    x.fromGrandparent && 19960327 ≤ x.transferred.stamp && (2006 ≤ x.lienYear || x.oldStepInLawTestMet)
  | _ => !x.fromGrandparent

def oldGoverned (t : Date) := 19861106 ≤ t.stamp && t.stamp < 20210216
def principal (x : Before19) : Bool :=
  match x.claim.premises with | .home original .. => original | _ => false

def oldAward (x : Before19) : Realty.Award :=
  let t := x.transferred
  let c := x.claim
  let own := Realty.beforeEnd c c.claimDate -- only qualifying third-party dispositions here
  if !(oldGoverned t && grandOK x && Realty.family c.parties &&
    c.certifiedNoCompetingBaseTransfer && x.eligibleRealtyAndCertifications) then .unavailable
  else if (ISO.within t 36 c.claimDate && (t.stamp < 19900930 || own)) ||
    c.mailedSupplementalOrEscape.any (fun d => ISO.within d 6 c.claimDate) ||
    (x.transferPrecedesFire && Realty.extension x.claimantAcquired c 36 c.claimDate)
    then .retroactive
  else if own then .prospective c.claimDate.year else .unavailable

def unused (x : Before19) :=
  1000000 - x.priorChargedToTransferor - (if x.fromGrandparent then x.grandfatheredGrandchildDebit else 0)

def unlimited (x : Before19) :=
  principal x && !x.fosterHomeGoingBackToBirthParent &&
    !(x.fromGrandparent && x.grandchildGotParentResidence)

-- The residence denied treatment under (a)(3)(B) counts against
-- the limit. Separate treatment of a foster residence requires review.
def protectedOld (x : Before19) :=
  if oldAward x == .unavailable then 0 else if unlimited x then x.fullCashBefore
  else if x.excluded62fOr65bAndNotOriginal || x.fosterHomeGoingBackToBirthParent then 0
  else min x.fullCashBefore (min (unused x) x.allocatedToUnit)

theorem split_date (d : Date) (h : d.stamp ≥ 20210216) : oldGoverned d = false := by
  simp [oldGoverned, Nat.not_lt.mpr h]

theorem cap_per_giver (x : Before19) (h : unlimited x = false) :
    protectedOld x ≤ unused x := by
  unfold protectedOld; simp only [h, Bool.false_eq_true, ↓reduceIte]; split <;> (try split) <;> omega

inductive Inspector where
  | party | spouse | representative | trustee | personalRepresentative | publicReader
  deriving DecidableEq

def disclosure (who : Inspector) := who != .publicReader

structure Potential where
  firstDays : Option Nat
  secondWarnedDays : Option Nat
  countyAuthorized : Bool
  reasonableActualCost : Nat
  eligible : Bool

def mayRenotify (n : Potential) := n.firstDays.any (· > 45)
def filingFee (n : Potential) :=
  if mayRenotify n && n.secondWarnedDays.any (· > 60) && n.countyAuthorized then
    min n.reasonableActualCost 175 else 0

def admin (n : Potential) (who : Inspector) :=
  let f := filingFee n
  (mayRenotify n, f, (if n.eligible then 0 else f), disclosure who)

theorem actual_limit (n : Potential) : filingFee n ≤ 175 ∧ filingFee n ≤ n.reasonableActualCost := by
  unfold filingFee; split <;> omega

def parental : Article "CA:63.1" := ⟨direct
  (fun p : Before19 × Potential × Inspector => oldGoverned p.1.transferred)
  (fun p => (oldAward p.1, protectedOld p.1, admin p.2.1 p.2.2, !principal p.1))⟩

-- Apply the indexed limit once per legal farm parcel. Identify a
-- separately eligible principal home and the reasonable site first.
-- The supplied cessation date accounts for eligible successors.
structure Home19 where
  unit : Realty.Transfer
  assessorAcceptsProof : Bool
  continuedByExemptSuccessor : Bool
  successorFiledWithinYear : Bool
  lastOccupantLostQualification : Option Date
  notices : Potential
  requesting : Inspector

def endEnrollment (p : Home19) :=
  if p.continuedByExemptSuccessor && p.successorFiledWithinYear then none
  else if (Realty.value p.unit 0).award == .unavailable then none
  else p.lastOccupantLostQualification.map fun d => (d,d.year+1,p.unit.fullCash)

def familyNow (p : Home19) :=
  (Realty.transferValue p.unit, endEnrollment p, admin p.notices p.requesting,
    "Remove at cessation. Enroll transfer-date base factored forward at next lien. Late exclusion factors to filing year including new construction. BOE emergency regulations and forms after assessors consultation.")

def familyProperty : Article "CA:63.2" := ⟨direct
  (fun p => p.unit.date.valid2025 && p.assessorAcceptsProof) familyNow⟩

theorem occupant_chain (p : Home19) (ok : p.continuedByExemptSuccessor = true)
    (filed : p.successorFiledWithinYear = true) : endEnrollment p = none := by
  simp [endEnrollment,ok,filed]

end TaxLaw.Replacement
