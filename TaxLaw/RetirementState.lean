import TaxLaw.RetirementIncome

namespace TaxLaw.Pension
open SourceReading

structure Portability where
  part10Part10point2OrPart11 : Bool
  year : Nat
  publicLaw10716Section : Nat
  internalCodeSection : Nat
  section1122hOfTRA86 : Option Nat
  distribution : Bool
  trusteeTransfer : Bool
  speciallyDisplaced : Bool

def distribution641 (x : Portability) :=
  x.part10Part10point2OrPart11 && x.year > 2001 && x.distribution &&
    x.publicLaw10716Section == 641 &&
    ([72,219,401,402,403,408,415,457].contains x.internalCodeSection ||
      x.section1122hOfTRA86 == some 3 || x.section1122hOfTRA86 == some 5)

def transfer647 (x : Portability) :=
  x.part10Part10point2OrPart11 && x.year > 2001 && x.trusteeTransfer &&
    x.publicLaw10716Section == 647 && [403,457].contains x.internalCodeSection

def adopted (x : Portability) := !x.speciallyDisplaced
def rolloverActs : Article "CA:17501.5" := ⟨direct distribution641 adopted⟩
def trustTransfer : Article "CA:17501.7" := ⟨direct transfer647 adopted⟩

theorem no_transfer_before_2002 (x : Portability) (h : x.year ≤ 2001) :
    distribution641 x = false ∧ transfer647 x = false := by
  simp [distribution641,transfer647,Nat.not_lt.mpr h]

inductive Secure
  | iraIndex108 | higher109 | simple117 | other
  deriving DecidableEq

def newLimits : Article "CA:17501.8" :=
  ⟨direct (fun x : Secure × Bool => x.1 != .other && !x.2)
    (fun x => (x.1,20291001))⟩

-- 2025 regular non-SIMPLE 401(k) elective deferrals.
def room401k (age wages : Nat) (permitsCatchup : Bool) :=
  min wages (23500 + (if age < 50 || !permitsCatchup then 0
                       else if 60 ≤ age && age ≤ 63 then 11250 else 7500))

theorem catchup_range :
    room401k 59 40000 true = 31000 ∧ room401k 60 40000 true = 34750 ∧
    room401k 63 40000 true = 34750 ∧ room401k 64 40000 true = 31000 :=
  by decide +kernel

-- Report the same §408(o) information under chapter 2 of part 10.2.
def disclosure : Article "CA:17508" :=
  ⟨direct (fun x : Bool × List Nat => x.1) (fun x => (18501,x.2))⟩
def noFundingTax : Article "CA:17509" :=
  ⟨direct (fun x : String => ["413(b)(6)","413(c)(5)"].contains x) (fun _ => false)⟩

inductive FutureRule
  | rateOnEstablishedBase (amount : Nat)
  | excessIncome100Percent | trusteeSelection | reportsToSecretary | remainder
  deriving DecidableEq

inductive Applied
  | substitute (dollars : Nat) | omit | alsoFileFTBSameTimeAndManner | federalSubjectToOverride
  deriving DecidableEq

/-- §17509.5 does not establish the amount of an additional tax base.
    §530A(d)(2) in the snapshot actually concerns contract investment. -/
def youth : FutureRule → Applied
  | .rateOnEstablishedBase n => .substitute ((n+20)/40)
  | .excessIncome100Percent | .trusteeSelection => .omit
  | .reportsToSecretary => .alsoFileFTBSameTimeAndManner
  | .remainder => .federalSubjectToOverride

def futureAccount : Article "CA:17509.5" :=
  ⟨direct (fun x : Nat × FutureRule => decide (x.1 ≥ 2026)) (fun x => youth x.2)⟩

theorem no_2025_charge (r : FutureRule) :
    applyWhen (Subject.mk (some true) (2025,r)) (decide (2025 ≥ 2026)) (youth r) = .outside := by
  simp [applyWhen,unavailable]

structure Thrift where
  fundUnderTitle5 : Bool
  override : Bool
  contribution : Nat
  qualifies401k4B : Bool
  limit402e3 : Nat

def fund (x : Thrift) :=
  if x.qualifies401k4B then min x.limit402e3 x.contribution else 0

def thrift : Article "CA:17510" :=
  ⟨direct (fun x => x.fundUnderTitle5 && !x.override) (fun x => ((401,501),fund x))⟩

end TaxLaw.Pension
