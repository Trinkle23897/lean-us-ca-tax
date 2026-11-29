import TaxLaw.ResidenceCases
namespace TaxLaw.Rebuilding
open Lean
open Quoted Conditional Disposition
set_option maxRecDepth 20000

theorem converted_property (ca : Bool) (x : Conversion) (p : Bought) :
    (conversionAnswer ca (.property x p) = .noGain ↔
      involuntary x.reason ∧ !forbidden p.parties ∧ similarUse ca x p) ∧
    (∀ (base returned : Nat) (profitLoss : Int),
      postEvent ca (.property base returned profitLoss) = .carry ((base:Int) - returned + profitLoss)) := by
  simp [conversionAnswer,postEvent]

theorem hazard_program :
    conversionAnswer false (.deem .governmentStaffordOrFloodMitigation) = .yes true ∧
    caConversion (.deem .governmentStaffordOrFloodMitigation) = .sectionReferenceReview "1033(k) hazard" ∧
    caConversion (.microwaveOrHazard true) = .sectionReferenceReview "1033(j) microwave" ∧
    conversionAnswer false .references = .references 1223 1231 121 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem corporate_rule (k : Kin) :
    (restricted k ↔ k.cCorporation ∨ k.cPartnershipMaximumCapitalOrProfitPPM > 500000 ∨
       k.totalPositiveRealizedInTaxYear > 100000) ∧
    (k.cCorporation → (forbidden k ↔ k.related267or707 ∧ !k.portionBoughtFromUnrelatedDuringPeriod)) := by
  simp [forbidden,restricted]; grind

def ownerRestriction (entity : Kin) (owners : List Kin) :=
  (forbidden entity,owners.map forbidden)

theorem partner_tests (k : Kin) (owners : List Kin) :
    (ownerRestriction k owners).1 = forbidden k ∧
    ((ownerRestriction k owners).2.contains true ↔ ∃ q ∈ owners, forbidden q) := by
  simp [ownerRestriction]

theorem deadline_extension (x : Conversion) (ca : Bool) (later : Date) (h : x.laterDateGranted = some later) :
    (conversionWindow ca x).1 ≤ x.disposed.stamp ∧
    (conversionWindow ca x).2 ≥ later.stamp ∧
    (conversionWindow ca x).2 ≥ (ISO.afterMonths x.firstGainYearCloses (replacementYears ca x * 12)).stamp := by
  simp [conversionWindow,h]; omega

theorem assessment_time (v : NoticeInterval) (d : Date) (e : v.election) :
    conversionAnswer false (.declaration v) =
      .periodOpenAtLeastTo (ISO.afterMonths v.noticeOfReplacementOrIntentNotToReplace 36) ∧
    conversionAnswer true (.declaration v) =
      .periodOpenAtLeastTo (ISO.afterMonths v.noticeOfReplacementOrIntentNotToReplace 48) ∧
    (∀ ca beforeYear, conversionAnswer ca (.earlierYear true beforeYear d) =
       if beforeYear then .periodOpenAtLeastTo d else .ordinary) := by
  simp [conversionAnswer,floorOnAssessment,e]

theorem business_replacement (x : Conversion) (p : Bought) (ca : Bool) :
    interpret (.implication businessType) (some true) (given x.disasterInvestmentOrBusiness) =
        implied x.disasterInvestmentOrBusiness ∧
    (x.disasterInvestmentOrBusiness → p.tangibleBusinessType → similarUse ca x p) ∧
    (p.personalTransmissionOrStorageByNonprofitWaterUtility → similarUse true x p) :=
  ⟨consequences businessType (by decide) _,by simp [similarUse]; grind⟩

theorem like_kind (x : Conversion) (p : Bought) (ca : Bool)
    (h : condemned ca x) (late : 19761231 < x.disposed.stamp) (k : x.disasterHomeOrContents = false)
    (l : p.likeKindOrAdRealInterestHeldForBusinessOrInvestment) :
    replacementYears ca x = 3 ∧ (!p.stock → similarUse ca x p) ∧
    (p.stock → similarUse ca x {p with likeKindOrAdRealInterestHeldForBusinessOrInvestment := false} =
       similarUse ca x p) := by
  have a : assistedWeather x.reason = false := by
    cases m : x.reason <;> simp [assistedWeather,condemned,taking,m] at *
  simp [replacementYears,a,k,h,late,similarUse,l]; grind

theorem display_choice (d : Display) (qualified : d.rigidPermanentPublicAd && d.timelyElection)
    (kept : d.revokeRequested = false ∨ d.agencyConsent = false) :
    displayElection .federal d = some (!d.federal179) ∧
    displayElection .individualCA d = some true ∧
    (d.expense24356dot2 → displayElection .companyCA d = some true) := by
  simp [displayElection] at *; grind
end TaxLaw.Rebuilding
