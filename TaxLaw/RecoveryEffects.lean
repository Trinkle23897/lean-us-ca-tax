import TaxLaw.RuralLandEffects

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw Succession

structure SpecialFarmCase where
  tax : RuralReturn
  heldThroughCloselyHeldBusiness : Bool
  discretionaryTrustOfQualifiedHeirs : Bool
  deriving Repr, ToJson, FromJson

def afterSpecialValuation (s : RuralReturn) : List EstimateLine :=
  let x := s.facts
  let e := s.event
  let r := ruralReturn s
  let live := periodIncludes x.death e
  let hit := recaptureEvent x e
  let due := r.isSome && hit
  let wood := woodlandElection x && e.severanceOrTimberRight
  let split := e.portionDisposedOrCeased.1 < e.portionDisposedOrCeased.2
  let tax := ((r.map (·.additionalCents)).getD 0)
  let earlier := e.previousTaxOnOtherPortionsCents
  let benefit := (r.map (·.taxBenefitForInterestCents)).getD 0
  let available := benefit-earlier
  let before := beforeReplacement e benefit
  let value := 100*valueReceived e
  let part := specialPortionCents e
  [taxLine live "Within the ten-year period as extended and before the heir's death.",
   taxUnless (live && e.disposed) (e.withinHeirFamily || e.qualifiedConservationContribution) "Disposition outside the family.",
   taxLine (live && endedUse x.death e) "Cessation of qualified use.",
   installmentLine due tax ++ missingEstimate r.isNone "Check valuation, dates, credits, allocation and prior transactions.",
   installmentLine (due && !wood) before,
   installmentLine r.isSome benefit,
   installmentLine (due && !wood) (value-part),
   farmRate (r.isSome && ((ruralReduction x).getD 0) > 0) e.attributableReduction ((ruralReduction x).getD 0),
   baseLine r.isSome e.attributableReduction,
   optionalDollars r.isSome (ruralReduction x),
   installmentLine r.isSome ((r.map (fun v => v.federalBeforeCents-v.federalAfterCents)).getD 0),
   farmRate (due && split) e.portionDisposedOrCeased.1 e.portionDisposedOrCeased.2,
   installmentLine (due && split) part,
   installmentLine (due && earlier + e.pastTimberTaxCents > 0) (available-e.pastTimberTaxCents),
   taxLine wood "Standing timber on elected qualified woodland.",
   taxLine wood "Treat severance or disposition as disposition of a portion.",
   installmentLine (due && wood) before,
   installmentLine wood value,
   installmentLine (due && wood) (timberCeiling e available),
   taxLine wood "A transferred right to sever has the effect of severance.",
   taxUnless (live && (e.disposed || endedUse x.death e)) e.priorAwardOnSamePortion "Apply only one trigger per portion.",
   quarterDate (due && tax > 0) (later e.day 6),
   installmentLine due ((r.map (·.personallyDueCents)).getD 0)]

def heirManagementLines (x : RuralEstate) (e : FarmEvent) : List EstimateLine :=
  let m := e.material
  let d := x.death
  let grace := grantedGrace d e
  let during := grace && e.day.stamp < e.firstUseAfterDeath.stamp
  [taxLine (endedUse d e) "Cessation test met.",
   taxUnless e.ceasedUse (leaseProtected m || during) "Original qualified use ended.",
   numbers (failedParticipation m) (m.noMaterialWhileDecedent + m.noMaterialWhileHeirs - countedManagement m),
   numbers true m.noMaterialWhileDecedent,
   numbers true (m.noMaterialWhileHeirs-countedManagement m),
   quarterDate grace e.firstUseAfterDeath,
   taxLine during "No tax solely for nonuse before timely commencement.",
   numbers grace (initialGapDays d e),
   taxLine (countedManagement m > 0) "Count nonroutine business management.",
   numbers (eligibleManager m) m.heirMadeBusinessDecisions,
   numbers (canUseFiduciary m) m.fiduciaryMadeBusinessDecisions,
   numbers (eligibleManager m) (countedManagement m),
   taxLine (eligibleManager m) "Eligible qualified heir.",
   taxLine m.spouse "Surviving spouse.",
   taxLine m.youngerThan21 "Under twenty-one during the relevant period.",
   taxLine m.unableToParticipate "Disabled within (b)(4)(B).",
   taxLine m.student152InTheseYears "Student.",
   taxLine m.student152InTheseYears "Count periods in a calendar year of student status under §152(f)(2).",
   taxLine (leaseProtected m) "Family net cash lease alone does not defeat qualified use.",
   taxLine e.qualifiedConservationContribution "Disregard §170(h) conservation contribution as a disposition."]

def replacementLines (q : SpecialFarmCase) : List EstimateLine :=
  let e := q.tax.event
  let r := ruralReturn q.tax
  let on := r.isSome && recaptureEvent q.tax.facts e
  let deadline := assessmentFloor e
  let gain := (r.map (·.taxBenefitForInterestCents)).getD 0
  let tax := (r.map (·.additionalCents)).getD 0
  let gross := beforeReplacement e gain
  let relief := reliefAmount e gross
  let converted := conversion1033 e
  let free := e.qualifiesAndSameUse
  let cost := e.replacementCostOrExchangeFMV
  let covers := free && cost ≥ e.realized
  let bought := e.replacement == .timelyPurchase1033a2
  let exchanged := e.replacement == .likeKind1031 && free
  let mixed := exchanged && e.otherPropertyIn1031
  [taxLine on "Apply the assessment period for the additional estate tax.",
   quarterDate (on && deadline.isSome) (deadline.getD e.day) ++
     missingEstimate (on && deadline.isNone) "Check the required notices before closing the assessment period.",
   taxLine (on && deadline.isSome) "Assessment permitted within the three-year period despite other time bars.",
   taxLine q.heldThroughCloselyHeldBusiness "Apply §2032A and §6324B regulations for indirect business interests." ++
    taxLine (q.heldThroughCloselyHeldBusiness && q.discretionaryTrustOfQualifiedHeirs) "Count as a present interest.",
   taxLine converted "Compulsory or involuntary conversion.",
   installmentLine (on && converted && covers) tax,
   installmentLine (on && converted && !covers) tax,
   installmentLine (on && converted) relief,
   farmRate (on && converted && gross > 0 && !covers) relief gross,
   farmRate (on && converted && free && !covers) cost e.realized,
   taxLine (converted && free) "Track the successor interest for later recapture.",
   baseLine (converted && free) cost,
   installmentLine (on && converted) tax,
   taxLine (converted && free) "Apply the adjusted participation period.",
   numbers (converted && free) e.daysExcludedForConversionInParticipationWindow,
   taxLine (converted && free) "Count participation with respect to converted property.",
   taxLine converted "Apply the conversion and replacement definitions.",
   taxLine converted "Conversion under §1033.",
   taxLine (converted && free) "Qualified replacement real property.",
   baseLine (free && e.replacement == .converted1033a1) cost,
   baseLine (free && bought) cost,
   taxLine (converted && free) "Same qualified use.",
   taxLine bought "Use the purchase rules of the last sentence of §1033(a)(2)(A).",
   installmentLine (on && exchanged && !mixed) tax,
   installmentLine (on && mixed) tax,
   farmRate (on && mixed && gross > 0) relief gross,
   farmRate (on && mixed) cost e.market,
   quarterDate mixed e.day,
   taxLine exchanged "Track qualified exchange property under subsection (c).",
   baseLine exchanged cost,
   installmentLine (on && exchanged) tax,
   taxLine exchanged "Participation on exchanged property counts on replacement.",
   taxLine exchanged "Replacement real property continues the original qualified use."]

def ruralEstateLines (q : SpecialFarmCase) : List EstimateLine :=
  let x := q.tax.facts
  let e := q.tax.event
  specialAtDeath x ++ afterSpecialValuation q.tax ++ heirManagementLines x e ++
  farmAgreementLines x.agreement ++ familyAndFarmLines x e ++ appraiseFarmLines x ++
  passageAndWoodLines x e ++ replacementLines q

/-- Synthetic five-year averages and a sale of a tenth of the entire qualified interest. -/
def workedFarm : RuralReturn :=
  let b := domesticTransfer 2025 20000000
  let comp := fun (y : Nat) => FarmYear.mk y 10000 (some 160000) none 0 500
  let p : FarmPrices := ⟨[comp 2020,comp 2021,comp 2022,comp 2023,comp 2024],
    false,true,false,none,none,none,none,none,none⟩
  let x : RuralEstate :=
    ⟨b.death,true,⟨true,true,false,false,none,90⟩,true,.descendant,false,.estate,.cropsOrAnimals,
     300000,false,⟨60,65,0,false,none,none,0,true⟩,⟨.none,false,0,0⟩,false,false,
     b.grossForTax,0,10000000,0,5000000,0,5000000,p,none⟩
  let m : MaterialUse := ⟨false,true,false,false,false,false,10,4,0,0⟩
  let e : FarmEvent :=
    ⟨⟨2026,4,30⟩,none,b.death,0,false,true,false,false,false,m,3580000,1420000,(1,10),true,
      450000,450000,0,false,0,0,.none,false,0,false,some ⟨2026,5,15⟩,none,none,false⟩
  ⟨x,b,[],0,0,e,true⟩
def halfReplaced : RuralReturn :=
  let event := {workedFarm.event with
    replacement := .timelyPurchase1033a2
    qualifiesAndSameUse := true
    replacementCostOrExchangeFMV := 225000
    replacementDecisionNotified := some ⟨2026,8,11⟩}
  {workedFarm with event}

end TaxLaw.IncomeDeductionsLaw
