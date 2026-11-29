import TaxLaw.SpecialLoss
import TaxLaw.SourceReading

namespace TaxLaw.Loss
open SourceReading

structure USClaim where
  year : Nat
  nonLife : Bool
  baseWithout172199A250 : Nat
  oldCarry : Nat
  newerAvailable : Nat

def entitled (x : USClaim) :=
  deductibleUS x.year x.nonLife x.baseWithout172199A250 x.oldCarry x.newerAvailable

def federal : Article "US:172" :=
  ⟨checked (fun x : USClaim => decide (x.year ≥ 2021)) USClaim.nonLife
   (fun x => x.oldCarry+min x.newerAvailable (Corp.eighty (x.baseWithout172199A250-x.oldCarry)))
   (fun x => x.oldCarry+x.newerAvailable) entitled
   (by intro x h; unfold entitled deductibleUS; grind)⟩

structure Activity where
  after469NotCorporation : Bool
  joint : Bool
  accounts : Trade
  statePrior : Nat

def ordinaryExcess (ca : Bool) :=
  checked Activity.after469NotCorporation Activity.joint
    (fun x => resolve ca false (result x.accounts) x.statePrior)
    (fun x => resolve ca true (result x.accounts) x.statePrior)
    (fun x => resolve ca x.joint (result x.accounts) x.statePrior)
    (by intro x _; cases x.joint <;> rfl)

def federalOperating : Article "US:461" := ⟨ordinaryExcess false⟩
def stateOperating : Article "CA:17560.5" := ⟨ordinaryExcess true⟩

def stateNet : Article "CA:25108" :=
  ⟨direct (fun x : Bool × Int × Int × Nat => x.1)
    (fun x => let a := statePosition x.2.1 x.2.2.1
              (a.1-min x.2.2.2 a.1,a.2))⟩

structure Original where
  business : Business
  corporate : Bool
  noSpecialElections : Bool
  eligibleLossFromBusiness : Nat
  entireYear : Nat
  includesTitle11 : Bool

def assessment (p : Original) :=
  let b := p.business
  let ord := if firstYears b then b.year+1-b.commencedInState else 0
  (refundClass b p.eligibleLossFromBusiness p.entireYear,
   caPeriod b.year ord p.includesTitle11,caBackPercent b.year)

def general (corp : Bool) :=
  direct (fun p : Original => p.noSpecialElections && p.corporate == corp) assessment

def modern (corp : Bool) :=
  direct (fun x : Bool × Nat => x.1 == corp && 2008 ≤ x.2)
    (fun x => (20, if caBackPercent x.2 > 0 then 2 else 0))

def vintageElection (corp : Bool) :=
  direct (fun z : Zone => z.company == corp && sourceEligible z) (fun z => (z.area,100,lastLocal z))

structure LocalYear where
  place : Zone
  year : Nat
  additionalBySuspension : Nat
  unused : Nat
  attributed : Nat
  paused : Bool

def region (kind : Region) (corp : Bool) :=
  direct (fun p : LocalYear => p.place.company == corp && p.place.area == kind && sourceEligible p.place)
   (fun p => useLocal p.place p.year p.additionalBySuspension p.unused p.attributed p.paused)

structure Assessment where
  year : Nat
  source : Nat
  taxpayer : Test
  otherwiseAbsorbable : Nat
  protectedDisaster : Bool
  validCarrybackFrom2013Through18 : Bool

def denial (x : Assessment) :=
  blocked x.year (x.protectedDisaster ||
    (x.year == 2011 && x.validCarrybackFrom2013Through18)) x.taxpayer

def additional (x : Assessment) :=
  if x.otherwiseAbsorbable = 0 then 0
  else if x.year ≥ 2024 then Corp.extensionYears x.source true
  else historical x.source (x.year < 2004) (2008 ≤ x.year && x.year < 2012) (x.year ≥ 2020)

def yearsAndEffect (x : Assessment) : Nat × Nat :=
  if denial x then (0,additional x) else (x.otherwiseAbsorbable,0)

def withinPause (a b : Nat) (company : Bool) (x : Assessment) :=
  x.taxpayer.corporate == company && a ≤ x.year && x.year < b &&
    (x.source < x.year || (x.validCarrybackFrom2013Through18 && x.source == 2013 && x.year == 2011))

def pauseRule (a b : Nat) (corp : Bool) :=
  checked (withinPause a b corp) (fun x => !denial x)
    (fun x => (0,additional x)) (fun x => (x.otherwiseAbsorbable,0)) yearsAndEffect
    (by intro x _; simp only [yearsAndEffect]; cases denial x <;> rfl)

theorem pause_consequences (s : Subject Assessment) (corp : Bool) :
    Rules.Clauses (s.governing = some true ∧ withinPause 2024 2027 corp s.facts = true)
      (denial s.facts = false) (unavailable s)
      (.effect (0,additional s.facts)) (.effect (s.facts.otherwiseAbsorbable,0))
      (applyWhen s (withinPause 2024 2027 corp s.facts) (yearsAndEffect s.facts)) := by
  unfold Rules.Clauses applyWhen yearsAndEffect; grind

def appraisal (corp : Bool) :=
  direct (fun p : Bool × Nat × Bool × Bool × Bool × Nat =>
    p.1 == corp && usableAppraisal p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1) (fun p => p.2.2.2.2.2)

def disaster (a b : Nat) (company : Bool) :=
  checked (fun x : DisasterClaim => x.company == company && activated x && a ≤ x.item && x.item ≤ b)
    electBack (fun x => award x false) (fun x => award x true) (fun x => award x (electBack x))
    (by intro x _; cases electBack x <;> rfl)

def individualGeneral : Article "CA:17276" := ⟨general false⟩
def companyGeneral : Article "CA:24416" := ⟨general true⟩

def individualOldElection : Article "CA:17276.1" := ⟨vintageElection false⟩
def companyOldElection : Article "CA:24416.1" := ⟨vintageElection true⟩

def individualZone : Article "CA:17276.4" := ⟨region .larz false⟩
def companyZone : Article "CA:24416.4" := ⟨region .larz true⟩

def individualCrop : Article "CA:17276.7" := ⟨region .affectedFarm false⟩
def companyCrop : Article "CA:24416.7" := ⟨region .affectedFarm true⟩

def individualShort : Article "CA:17276.3" := ⟨pauseRule 2002 2004 false⟩
def companyShort : Article "CA:24416.3" := ⟨pauseRule 2002 2004 true⟩

def individualRollover : Article "CA:17276.21" := ⟨pauseRule 2008 2012 false⟩
def companyRollover : Article "CA:24416.21" := ⟨pauseRule 2008 2012 true⟩

def individualTwenty : Article "CA:17276.22" := ⟨modern false⟩
def companyTwenty : Article "CA:24416.22" := ⟨modern true⟩

def individualInterrupted : Article "CA:17276.23" := ⟨pauseRule 2020 2022 false⟩
def companyInterrupted : Article "CA:24416.23" := ⟨pauseRule 2020 2022 true⟩

def individualCurrent : Article "CA:17276.24" := ⟨pauseRule 2024 2027 false⟩
def companyCurrent : Article "CA:24416.24" := ⟨pauseRule 2024 2027 true⟩

def individualLoan : Article "CA:17207.4" := ⟨appraisal false⟩
def companyLoan : Article "CA:24347.4" := ⟨appraisal true⟩

def individualDisasters : Article "CA:17207" := ⟨disaster 1 43 false⟩
def companyDisasters : Article "CA:24347.5" := ⟨disaster 1 43 true⟩

def individualHumboldt : Article "CA:17207.2" := ⟨disaster 44 44 false⟩
def companyHumboldt : Article "CA:24347.7" := ⟨disaster 44 44 true⟩

def individualImperial : Article "CA:17207.3" := ⟨disaster 45 45 false⟩
def companyImperial : Article "CA:24347.8" := ⟨disaster 45 45 true⟩

def individualFour : Article "CA:17207.6" := ⟨disaster 46 49 false⟩
def companyFour : Article "CA:24347.9" := ⟨disaster 46 49 true⟩

def individualMendocino : Article "CA:17207.7" := ⟨disaster 50 50 false⟩
def companyMendocino : Article "CA:24347.6" := ⟨disaster 50 50 true⟩

def individualSanMateo : Article "CA:17207.8" := ⟨disaster 51 51 false⟩
def companySanMateo : Article "CA:24347.10" := ⟨disaster 51 51 true⟩

def individualSantaCruz : Article "CA:17207.11" := ⟨disaster 52 52 false⟩
def companySantaCruz : Article "CA:24347.11" := ⟨disaster 52 52 true⟩

def individualSantaAna : Article "CA:17207.12" := ⟨disaster 53 53 false⟩
def companySantaAna : Article "CA:24347.12" := ⟨disaster 53 53 true⟩

def individualSanDiego : Article "CA:17207.13" := ⟨disaster 54 54 false⟩
def companySanDiego : Article "CA:24347.13" := ⟨disaster 54 54 true⟩

end TaxLaw.Loss
