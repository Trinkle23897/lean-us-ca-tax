import TaxLaw.SupplementFunds
import TaxLaw.RelatedLoss

namespace TaxLaw.Relief
open SourceReading Lean California

inductive Title where
  | owner | saleContract | cooperative (holdingNecessaryForExclusiveRight : Bool)
  | other
  deriving Repr, DecidableEq, FromJson, ToJson
def owns : Title → Bool
  | .other => false
  | .cooperative r => r
  | _ => true

/-- One dwelling unit. Allocate the shelter first, then land. -/
structure Sheltered where
  title : Title
  occupation : Realty.Occupation
  filing : Realty.FilingTime
  anyOwnerVeteranExemption : Bool
  shelterCents : Nat
  landCents : Nat
  deriving Repr, ToJson, FromJson

structure Assignment where
  shelter : Nat
  land : Nat
  creditedToCoopMember : Bool
  deriving Repr, ToJson, DecidableEq

def dwelling (x : Sheltered) : Assignment :=
  let e := Realty.homeowner (owns x.title) x.anyOwnerVeteranExemption x.occupation x.filing
  let total := Property.exemptCents e (x.shelterCents+x.landCents)
  ⟨min x.shelterCents total,total-x.shelterCents,x.title == .cooperative true && total > 0⟩

def principal : Article "CA:218" :=
  ⟨checked (fun _ => true) Sheltered.anyOwnerVeteranExemption dwelling (fun _ => ⟨0,0,false⟩)
    dwelling (by intro x _; cases v : x.anyOwnerVeteranExemption <;>
      simp [dwelling,Realty.homeowner,Property.exemptCents,v])⟩

theorem shelter_first (x : Sheltered) :
    (dwelling x).shelter ≤ x.shelterCents ∧ (dwelling x).land ≤ x.landCents ∧
    (0 < (dwelling x).land → (dwelling x).shelter = x.shelterCents) := by
  dsimp only [dwelling,Property.exemptCents]; omega

structure Care where
  prior : Bool
  title : Title
  wouldOccupyAndIntendsReturn : Bool
  rentedTo : Option Related.Kin
  veteranClaim : Bool
  shelter : Nat
  land : Nat
  deriving ToJson, FromJson, Repr

def inCare (c : Care) : Assignment :=
  dwelling ⟨c.title,.careFacility c.prior c.wouldOccupyAndIntendsReturn c.wouldOccupyAndIntendsReturn
      (c.rentedTo.any (fun k => !Related.family k)),.carried,c.veteranClaim,c.shelter,c.land⟩

def tenant (k : Related.Kin) : Care :=
  ⟨true,.saleContract,true,some k,false,300000,30000000⟩

theorem hospital :
    inCare (tenant .halfSibling) = ⟨300000,400000,false⟩ ∧
    inCare (tenant .collateralOrOther) = ⟨0,0,false⟩ := by decide +kernel

inductive Past where
  | humboldt | imperial | augustWildfires (proclaimedStart : Nat)
  | placer | januaryStorms (proclaimedStart : Nat) | kern | sanMateo

def disasterData : Past → String × Nat × List String
  | .humboldt => ("218.2",20100109,["Humboldt"])
  | .imperial => ("218.3",20100404,["Imperial"])
  | .augustWildfires d => ("218.4",d,["Los Angeles","Monterey"])
  | .placer => ("218.4",20090830,["Placer"])
  | .januaryStorms d => ("218.4",d,["Calaveras","Imperial","Los Angeles","Orange","Riverside","San Bernardino","San Francisco","Siskiyou"])
  | .kern => ("218.4",20100726,["Kern"])
  | .sanMateo => ("218.6",20100909,["San Mateo"])

structure PastCase where
  county : String
  disaster : Past
  casualtyFromSpecifiedProclaimedEvent : Bool
  qualifiedAsOf : Date
  titleUnchangedSinceEvent : Bool
  onlyReasonTemporaryDamageRebuildOrRelatedAccess : Bool

def preserved (z : PastCase) :=
  let (_,start,counties) := disasterData z.disaster
  z.casualtyFromSpecifiedProclaimedEvent && counties.contains z.county && z.qualifiedAsOf.stamp < start &&
   z.titleUnchangedSinceEvent && z.onlyReasonTemporaryDamageRebuildOrRelatedAccess
def preserveRule (s : String) :=
  direct (fun x => (disasterData x.disaster).1 == s) preserved
def humboldt : Article "CA:218.2" := ⟨preserveRule "218.2"⟩
def imperial : Article "CA:218.3" := ⟨preserveRule "218.3"⟩
def firesAndStorm : Article "CA:218.4" := ⟨preserveRule "218.4"⟩
def sanMateo : Article "CA:218.6" := ⟨preserveRule "218.6"⟩

def identify : Article "CA:218.5" :=
  ⟨direct (fun writtenAndConcurred : Bool × Bool => writtenAndConcurred.1 && writtenAndConcurred.2)
    (fun _ => "Assessor shall supply specified necessary claim identification")⟩
def identifyMilitary : Article "CA:205.6" :=
  ⟨direct (fun written : Bool => written)
    (fun _ => "Assessor may supply specified necessary claim identification")⟩
end TaxLaw.Relief
