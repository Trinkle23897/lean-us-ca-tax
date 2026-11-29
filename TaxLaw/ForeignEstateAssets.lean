import TaxLaw.DeathCollections
namespace TaxLaw.Succession
open Lean SourceReading
open California (Date)

-- Non-citizen non-domiciliary, current rules, no situs treaty.
inductive Location where
  | physical (inUS : Bool)
  | shares (issuerDomestic : Bool)
  | artwork (inUS importedExhibitionOnly nonprofitPublicLoan displayedOrInTransit : Bool)
  | debt (domesticObligorOrDeemed exemptDepositShortOrPortfolio : Bool) (contingentExcludedFromExemption : Nat)
  | insuranceOfDecedent
  | section2035through38 (usOnTransfer usAtDeath : Bool)
  | other (usByValidatedRule : Bool)
  deriving Repr, ToJson, FromJson
structure Located where
  estateInterest : Nat
  whereHeld : Location
  deriving Repr, ToJson, FromJson
def beforeExceptions : Location → Bool
  | .physical v | .shares v | .artwork v .. | .debt v .. | .other v => v
  | .section2035through38 b d => b || d
  | .insuranceOfDecedent => false
def situated (t : Located) : Nat :=
  if !beforeExceptions t.whereHeld then 0 else
  match t.whereHeld with
  | .artwork _ a b c => if a && b && c then 0 else t.estateInterest
  | .debt _ exempt taxable => if exempt then min taxable t.estateInterest else t.estateInterest
  | _ => t.estateInterest
def foreignScope : Article "US:2103" :=
  ⟨direct (fun _ : List Located => true) (fun xs => (xs.map situated).sum)⟩
def presumedLocal : Article "US:2104" := ⟨direct (fun _ => true) beforeExceptions⟩
def preferredLocal : Article "US:2105" := ⟨direct (fun _ => true) situated⟩
theorem domestic_share (v : Nat) :
    situated ⟨v,.shares true⟩ = v ∧ situated ⟨v,.insuranceOfDecedent⟩ = 0 := ⟨rfl,rfl⟩

-- Legacy covered expatriation under §877 only. Confirm death in
-- a covered year; do not treat a modern §877A exit as this rule.
structure Former where
  exited : Date
  section877bInDeathYear : Bool
  votesActualBP : Nat
  votesWithConstructiveBP : Nat
  valueWithConstructiveBP : Nat
  actualForeignShares : Nat
  usAssets : Nat
  worldwideAssets : Nat
def additionalUS (x : Former) :=
  if x.exited.stamp < 20080617 && x.section877bInDeathYear && x.votesActualBP ≥ 1000 &&
    (x.votesWithConstructiveBP > 5000 || x.valueWithConstructiveBP > 5000)
     then DRD.ratio x.usAssets x.worldwideAssets x.actualForeignShares else 0
def coveredYear : Article "US:2107" :=
  ⟨direct (fun x : Former => x.exited.valid && x.usAssets ≤ x.worldwideAssets && x.worldwideAssets > 0)
    additionalUS⟩
structure Notice where
  foreignExcessesFoundAndCountryMatches : Bool
  advanceNoticeBothChambersDays : Nat
  proclaimed : Date
  endedWithProperNotice : Option Date
  death : Date
def lawBefore1966 (q : Notice) :=
  q.foreignExcessesFoundAndCountryMatches && q.advanceNoticeBothChambersDays ≥ 30 &&
  q.death.stamp > q.proclaimed.stamp && q.endedWithProperNotice.all (fun d => q.death.stamp ≤ d.stamp)
def foreignDiscrimination : Article "US:2108" :=
  ⟨direct lawBefore1966 (fun _ => [2101,2102,2106,6018])⟩
theorem no_current_legacy (q : Former) (h : q.exited.stamp ≥ 20080617) :
    additionalUS q = 0 := by simp [additionalUS,show ¬q.exited.stamp < 20080617 by omega]
end TaxLaw.Succession
