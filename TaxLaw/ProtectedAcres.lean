import TaxLaw.RenewalDiscount
namespace TaxLaw.RestrictedLand
open SourceReading Procedure Merchants Lean
def habitat (hundredthAcres years : Nat) (governmentContract habitatPasture federalWater enrollment4238 : Bool) :=
 (hundredthAcres ≥ 15000 || enrollment4238) && years ≥ 10 && governmentContract && habitatPasture && federalWater
def listedRestriction (contract agreement : Bool) (scenic : Option Date) (easement wildlife : Bool) :=
 contract || agreement || scenic.any (fun d => d.valid && d.year < 1975) || easement || wildlife
def urban (areaHundredths ordinary factored : Nat) :=
 min (202*areaHundredths) (min ordinary factored)
theorem urban_cash_ceiling (a c f : Nat) : urban a c f ≤ c :=
 Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)

structure RangeQuality where
 soilInches : Nat
 fineLoamThroughClay : Bool
 rapidToSlow : Bool
 waterInchesTimes10 : Nat
 slopeBP : Nat
 frostFreeDays : Nat
 precipitationInchesTimes10 : Nat
 acresPerUnitTimes100 : Nat
 deriving Repr,ToJson,FromJson
def primeRange (q : RangeQuality) :=
 q.soilInches ≥ 12 && q.fineLoamThroughClay && q.rapidToSlow &&
 q.waterInchesTimes10 ≥ 25 && q.slopeBP < 3000 && q.frostFreeDays ≥ 80 &&
 q.precipitationInchesTimes10 ≥ 100 && q.acresPerUnitTimes100 < 1700
inductive OptionalClass where
 | prime16142 | range (q : RangeQuality) | other16142 | waterfowl
 deriving Repr,ToJson,FromJson
def leastBP : OptionalClass → Option Nat
 | .prime16142 => some 7000
 | .range q => if primeRange q then some 8000 else none
 | _ => some 9000
def localCap (k : OptionalClass) (uniformBP base assessed : Nat) : Option Value := do
 let least ← leastBP k
 if uniformBP < least then none else some ⟨min (assessed*10000) (base*uniformBP),10000⟩
theorem excessive_slope (q : RangeQuality) (h : q.slopeBP ≥ 3000) :
 leastBP (.range q) = none := by simp [leastBP, primeRange,show ¬ q.slopeBP < 3000 by omega]
-- §423.8 admission on request has no acreage floor. The §402.1
-- estimate and competing eligible estimate are separately appraised.
def specialHabitat (governmentRestricted requested : Bool) (restricted : Nat)
 (competing : Option Nat) : Option Nat :=
 if governmentRestricted && requested then some (min restricted (competing.getD restricted))
 else none
def habitatDefinition : Article "CA:421" :=
  ⟨onFacts (fun q : Nat × Nat × Bool × Bool × Bool × Bool =>
    let (area,term,governmental,limitedUses,federalWater,newEnrollment) := q
    habitat area term governmental limitedUses federalWater newEnrollment)⟩
def included : Article "CA:421.5" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (alreadyOpen,conservation10211) := q
    alreadyOpen || conservation10211)⟩
def listed : Article "CA:422" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Option Date × Bool × Bool =>
    let (openSpace,contract,agreement,scenic,easement,wildlife) := q
    openSpace && listedRestriction contract agreement scenic easement wildlife)⟩
def agEasement : Article "CA:422.5" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (openSpace,easement10211) := q
    openSpace && easement10211)⟩
def urbanZone : Article "CA:422.7" :=
  ⟨onFacts (fun q : Bool × Nat × Nat × Nat =>
    let (zoneContract,area,cash,base) := q
    if zoneContract then some (urban area cash base) else none)⟩
def localOption : Article "CA:423.3" :=
  ⟨onFacts (fun q : Bool × Bool × OptionalClass × Nat × Nat × Nat =>
    let (eligibleContract,allowed,typ,uniformBP,adjustedBase,otherwise) := q
    if eligibleContract && allowed then localCap typ uniformBP adjustedBase otherwise else none)⟩
def timberIncome : Article "CA:423.5" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (restrictedCommercial,acres,prudentRevenue) := q
    if restrictedCommercial then some (max prudentRevenue (2*acres)) else none)⟩
def stateMandated : Article "CA:423.8" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Option Nat =>
    let (governmentRestricted,requested,assessed402,other) := q
    specialHabitat governmentRestricted requested assessed402 other)⟩
def mustUse435 : Article "CA:423.9" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (timberZoned,open51240) := q
    timberZoned && !open51240)⟩
def mayModify : Article "CA:424" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (party,existingAgreementOrScenicDeed,alignsWith422) := q
    party && existingAgreementOrScenicDeed && alignsWith422)⟩
def mayIncludeMinerals : Article "CA:427" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (assessmentOfOpenSpace,minesMineralsOrQuarriesPresent) := q
    assessmentOfOpenSpace && minesMineralsOrQuarriesPresent)⟩
def noResidence : Article "CA:428" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (wouldQualify,residence,reasonableSite) := q
    wouldQualify && !(residence || reasonableSite))⟩
def bearingCrops : Article "CA:429" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat × Nat =>
    let (enforced,fruitNutTreesOrVines,exempt,landIncome,treeIncome) := q
    if enforced && fruitNutTreesOrVines && !exempt then some (landIncome+treeIncome, (0:Nat)) else none)⟩
def bestAgUse : Article "CA:430" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (enforced,agricultural,rebutted) := q
    enforced && agricultural && !rebutted)⟩
end TaxLaw.RestrictedLand
