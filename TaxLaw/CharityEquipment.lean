import TaxLaw.SpecialGifts

namespace TaxLaw.Charity

/-- Federal §170(e)(3). For §617, 1245, 1250 or 1252 recapture,
    separately reduce value by gain that §170(e)(3)(D) excludes. -/
structure CareGift where
  inventoryOrBusinessPropertyAsSpecified : Bool
  exempt501c3ExceptNonoperatingPrivate : Bool
  relatedUseSolelyIllNeedyInfants : Bool
  noConsiderationWrittenStatement : Bool
  fdcaSatisfiedTodayAnd180PriorDaysIfApplicable : Bool
  donorIsC : Bool
  foodFromTrade : Bool
  apparentlyWholesome : Bool

def qualifiesCare (p : CareGift) :=
  p.inventoryOrBusinessPropertyAsSpecified && p.exempt501c3ExceptNonoperatingPrivate &&
    p.relatedUseSolelyIllNeedyInfants && p.noConsiderationWrittenStatement &&
    p.fdcaSatisfiedTodayAnd180PriorDaysIfApplicable &&
    (if p.foodFromTrade then p.apparentlyWholesome else p.donorIsC)

def foodBasis4 (elected keeps471 capitalizes263A : Bool) (fmv basis : Nat) :=
  if elected && !keeps471 && !capitalizes263A then fmv else 4*basis

/-- Result in eighths of a dollar before percentage limits. -/
def foodValue8 (ca : Bool) (p : CareGift) (chosen keeps471 cap263A : Bool) (fmv basis : Nat) :=
  if !ca && p.foodFromTrade && qualifiesCare p then
    enhancedTwice (4*fmv) (foodBasis4 chosen keeps471 cap263A fmv basis)
  else 8*min fmv basis

def foodLimit (netBase requested : Nat) :=
  let used := min requested ((15*netBase+50)/100)
  (used,requested-used,pct netBase 1 - used)

theorem charity_food (q : CareGift) (e a b : Bool) (fmv cost received income : Nat) :
    foodValue8 true q e a b fmv cost = 8*min fmv cost ∧
      (foodLimit income received).1 + (foodLimit income received).2.1 = received ∧
      ((foodLimit income received).1 ≥ pct income 1 → (foodLimit income received).2.2 = 0) := by
  simp [foodValue8,foodLimit]; omega

structure Equipment where
  gift : California.Date
  completed : California.Date
  tangibleInventoryScientific : Bool
  nonService : Bool
  regularCorpNotPHC : Bool
  originalUseByDonee : Bool
  noExchange : Bool
  writtenStatements : Bool
  builtOrAssembled : Bool
  unrelatedParts : Nat
  basis : Nat
  fmv : Nat
  donee41e6AB : Bool
  usResearchOrTrainingPhysicalBiological : Bool
  californiaCollege : Bool
  eligibleInstructionOrResearch : Bool
  documentedInstructionAndSoftwareIfRequired : Bool
  filedFTBAndRelevantEducationalBody : Bool

def equipmentYear (c : California.Date) :=
  19830701 ≤ c.stamp && c.stamp ≤ 19931231

def equipment (ca : Bool) (p : Equipment) :=
  let built := p.builtOrAssembled && 2*p.unrelatedParts ≤ p.basis
  let elapsed := p.completed.stamp ≤ p.gift.stamp && p.gift.stamp ≤ (ISO.afterMonths p.completed 24).stamp
  let territory := if ca then equipmentYear p.gift && p.californiaCollege &&
    p.eligibleInstructionOrResearch && p.documentedInstructionAndSoftwareIfRequired &&
      p.filedFTBAndRelevantEducationalBody
    else p.regularCorpNotPHC && built && p.donee41e6AB && p.usResearchOrTrainingPhysicalBiological
  territory && elapsed && p.tangibleInventoryScientific && p.nonService &&
    p.originalUseByDonee && p.noExchange && p.writtenStatements

structure Computer where
  yearStarts : Nat
  gift : California.Date
  acquiredOrOriginallyCompleted : California.Date
  eligibleCorporationAndEquipment : Bool
  constructed : Bool
  unrelatedComponents : Nat
  reacquiredAfterConstruction : Bool
  originalUseByDonorOrDonee : Bool
  minimumStandards : Bool
  eligibleFinalSchoolLibraryOrSupport : Bool
  writtenAssuranceOfCAK12UseProductiveFitNoExchange : Bool
  foundationRoute : Bool
  noExchangeByFoundation : Bool
  regiftedAndNotifiedWithin30 : Bool
  basis : Nat
  fmv : Nat

def computerYear (start : Nat) :=
  !(20000101 ≤ start && start < 20011231) && start ≤ 20031231

def computer (c : Computer) :=
  let built := c.constructed && 2*c.unrelatedComponents ≤ c.basis
  let route := if c.foundationRoute then c.noExchangeByFoundation && c.regiftedAndNotifiedWithin30
    else (c.originalUseByDonorOrDonee || (built && c.reacquiredAfterConstruction)) && c.minimumStandards
  computerYear c.yearStarts && route && c.eligibleCorporationAndEquipment &&
    c.eligibleFinalSchoolLibraryOrSupport && c.writtenAssuranceOfCAK12UseProductiveFitNoExchange &&
    c.acquiredOrOriginallyCompleted.stamp ≤ c.gift.stamp &&
      c.gift.stamp ≤ (ISO.afterMonths c.acquiredOrOriginallyCompleted 36).stamp

theorem stale_california_bonuses (r : Equipment) (c : Computer)
    (r25 : r.gift.stamp ≥ 20250101) (c25 : c.yearStarts ≥ 20250101) :
    equipment true r = false ∧ computer c = false := by
  simp [equipment,computer,equipmentYear,computerYear,show ¬ r.gift.stamp ≤ 19931231 by omega,
    show ¬ c.yearStarts ≤ 20031231 by omega]

/-- 2025 grants under §170(b)(2)(B),(C). California imports the
    older farmer sunset and excludes the ANCSA extension outright. -/
def specialCorporate (ca approvedQCC nontradedFarmRestricted nativeANCSA : Bool) :=
  !ca && approvedQCC && (nontradedFarmRestricted || nativeANCSA)

def corporationGiftLimit (ca approvedQCC farm native : Bool) (basis : Int) (ordinary other : Nat) :=
  if specialCorporate ca approvedQCC farm native then corporateRoom basis ordinary other
  else corporateRoom basis (ordinary+other) 0

theorem state_general_percent (q farm native : Bool) (b : Int) (n x : Nat) :
    (corporationGiftLimit true q farm native b n x).1 ≤ pct b.toNat 1 ∧
    (corporationGiftLimit true q farm native b n x).2 = 0 := by
  simp [corporationGiftLimit,specialCorporate,corporateRoom]; omega

end TaxLaw.Charity
