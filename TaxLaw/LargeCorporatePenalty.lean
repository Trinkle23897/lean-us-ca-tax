import TaxLaw.CorporateUnderstatementBase
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw

inductive CorporateDefenseKind where
  | law | allocation | accounting | reliance
  deriving DecidableEq
def whichCorporateDefense : UnderstatementCause → CorporateDefenseKind
  | .law .. => .law
  | .allocation .. => .allocation
  | .federalMethod .. => .accounting
  | .writtenAdvice .. => .reliance
def corporateReliefBy (x : CorporationPenalty) (k : CorporateDefenseKind) :=
  x.itemsOfTarget.any fun i => i.dollars > 0 &&
    i.causes.any (fun c => whichCorporateDefense c == k && corporateDefense x c == some true)
def largePenaltyRefundCeiling (x : CorporationPenalty) (chargeCents : Nat) :=
  if !x.allegingFTBComputationError then 0
  else min x.refundSoughtCents (x.amountPaidToSatisfyPenaltyCents - chargeCents)
def largeCorporateRows (src : String) (x : CorporationPenalty) : Plan Effect :=
  let amount := largeCorporateCents x
  let charge := amount.getD 0
  let initial := x.yearStarts.year
  let covered := x.target.part11 && initial ≥ 2003 && amount.isSome &&
    corporateAssessmentOpen x.underlyingAssessment == some true
  let tested := covered && corporateThresholdHit x
  let group := combinedThresholdBase x
  let law := tested && corporateReliefBy x .law
  let allocation := tested && corporateReliefBy x .allocation
  let excluded := (corporateExcluded x).getD 0
  let filed := controllingLawDate x == x.target.originalFiled
  ⟨src,[
    [clause tested False (.instruction "The Part 11 understatement exceeds the applicable threshold."),
     clause (covered && !tested) False (.instruction "The understatement does not exceed the threshold."),
     clause amount.isNone False (.review "Check the original return, underlying assessment window, dates and distinct explanatory items.")],
    [clause covered False (.cents 100000000)],
    [clause (covered && initial ≥ 2010) False (.cents (20 * group.statutoryReportedIncluding338))],
    [clause (covered && combinedMember x.target) False
      (.instruction "For the threshold include all Part 11 members required or authorized in this combined report."),
     clause (covered && combinedMember x.target) False (.cents (100 * Sanctions.gap group))],
    [clause amount.isSome False (.cents charge)],
    [clause (covered && initial < 2008) False (.cents (100 * memberShown x x.target))],
    [clause (covered && initial ≥ 2015) False
       (.cents (100 * increaseFor338 x.target x.yearStarts (underlyingDay x))),
     clause (covered && initial ≥ 2015) False (.instruction "A timely section 338 increase is already reflected. Include a qualifying late first increase once.")],
    directRow (charge > 0) "This penalty is additional to other penalties under Parts 10.2 and 11.",
    directRow covered "Do not apply Article 3 deficiency procedures to assessment or collection of this penalty.",
    [clause (amount.isSome && x.refundSoughtCents > 0) False
       (.instruction "Only FTB computation error supports a refund or credit. Verify the error and other claim requirements up to this ceiling."),
     clause (amount.isSome && x.refundSoughtCents > 0) False (.cents (largePenaltyRefundCeiling x charge))],
    [clause (tested && excluded > 0) False (.instruction "Exclude distinct amounts protected by (f) or (g) once before applying the penalty rate."),
     clause tested False (.cents (100*excluded))],
    directRow law "Exclude the part attributable to a change of law after the controlling date.",
    [clause (tested && filed) False (.deadline x.target.originalFiled)],
    [clause (tested && !filed) False (.deadline x.target.dueIncludingExtensions)],
    directRow law "Qualifying law includes statute, regulation, counsel ruling or published California or federal decision.",
    directRow covered "FTB must implement the change-of-law rule reasonably.",
    directRow allocation "Exclude the part attributable to an FTB section 25137 method correcting unrepresentative allocation or apportionment.",
    directRow (tested && corporateReliefBy x .accounting) "Exclude the applicable section 446 change consented to after the unextended due date.",
    directRow (tested && corporateReliefBy x .reliance) "Exclude reasonable reliance on the FTB Chief Counsel's written ruling.",
    directRow covered "The underlying assessment window is open for a taxable year beginning in 2003 or later.",
    directRow (covered && initial ≥ 2010) "Apply the 2010 change to the threshold.",
    directRow (covered && initial ≥ 2015) "Apply the general 2015 changes to the election and method rules.",
    directRow allocation "Section 25137 relief reaches earlier years still open on September 30, 2015."]⟩

def corporationAtMargin : TaxShownByMember :=
  ⟨true,true,false,12000001,⟨2022,3,11⟩,10000000,⟨2022,4,15⟩,⟨2022,10,15⟩,[],0⟩
def corporateMarginExample : CorporationPenalty :=
  ⟨⟨2021,1,1⟩,revisedNpa,corporationAtMargin,[],
    [⟨1,[.law .statute ⟨2022,3,12⟩ true,.allocation true true]⟩],none,40000001,1,true⟩
def smallGroupMember : TaxShownByMember :=
  {corporationAtMargin with originalTaxDollars := 500, liabilityDollars := 600500}
theorem large_threshold_is_strict_and_grouped :
    largeCorporateCents corporateMarginExample = some 40000000 ∧
    largeCorporateCents {corporateMarginExample with
       target := {corporationAtMargin with liabilityDollars := 12000000}} = some 0 ∧
    largeCorporateCents {corporateMarginExample with
      target := smallGroupMember, itemsOfTarget := [],
      otherMembers := [{smallGroupMember with liabilityDollars := 400500}]} = some 0 ∧
    largeCorporateCents {corporateMarginExample with
      target := smallGroupMember, itemsOfTarget := [],
      otherMembers := [{smallGroupMember with liabilityDollars := 400501}]} = some 12000000 :=
  by decide +kernel
theorem first_election_and_later_consent :
    memberShown corporateMarginExample {corporationAtMargin with revisions :=
       [⟨⟨2022,11,6⟩,10000050,true,50⟩,⟨⟨2022,11,5⟩,10000010,true,10⟩]} = 10000010 ∧
    corporateDefense corporateMarginExample (.federalMethod ⟨2022,4,15⟩ true) = some false ∧
    corporateDefense corporateMarginExample (.federalMethod ⟨2022,4,16⟩ true) = some true :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
