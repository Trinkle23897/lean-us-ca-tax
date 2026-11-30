import TaxLaw.FamilyRetainedEquity

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive InterestPayment where
  | annuity | percentageOfAnnualValue | fixedRemainder | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Term2702 where
  | none | forLife | forYears
  deriving Repr, DecidableEq, ToJson, FromJson

structure TermGrant where
  recipient : Kin2701
  holder : Kin2701
  otherInterestsQualified : Bool := false
  atLeastAnnual : Bool := false
  meetsRegulatoryTerms : Bool
  typeOfPayment : InterestPayment
  incomplete : Bool := false
  personalResidence : Bool := false
  regulatoryException : Bool := false
  term : Term2702 := .none
  familyJointPurchase : Bool := false
  tangibleNegligibleEffect : Bool := false
  establishedResaleValue : Nat := 0
  value7520 : Nat
  ordinaryRetainedValue : Nat
  transferredPortion : Nat
  consideration : Nat := 0
  deriving Repr, ToJson, FromJson

def valuationTerm (q : TermGrant) : Succession.TrustInterest :=
  let kind := if !q.meetsRegulatoryTerms then Succession.RetainedTrust.other
    else if q.typeOfPayment == .fixedRemainder && q.otherInterestsQualified then
      .noncontingentRemainderAllOthersQualified
    else if q.atLeastAnnual && (q.typeOfPayment==.annuity || q.typeOfPayment==.percentageOfAnnualValue)
      then .qualifiedAnnualFixedOrPercent else .other
  ⟨family2704 q.recipient,holder2701 q.holder,q.incomplete,
    q.personalResidence || q.regulatoryException,kind,q.value7520,q.transferredPortion⟩

def termRetained (q : TermGrant) :=
  let t := valuationTerm q
  if !Succession.subjectTerm t then q.ordinaryRetainedValue
  else if q.term != .none && q.tangibleNegligibleEffect then q.establishedResaleValue
  else Succession.keptValue t

def termChargeable (q : TermGrant) :=
  if q.incomplete then 0 else q.transferredPortion-termRetained q-q.consideration

def termRows2702 (q : TermGrant) : TradeRows :=
  let t := valuationTerm q
  let special := Succession.subjectTerm t
  let qualified := t.kept != .other
  let life := q.term == .forLife
  let years := q.term == .forYears
  let term := life || years
  let tangible := term && q.tangibleNegligibleEffect && special
  let ordinary := special && !tangible
  let joint := term && q.familyJointPurchase && t.recipient != .none
  [[valueIf special (termChargeable q)],[valueIf (ordinary && !qualified) 0],
   [valueIf (ordinary && qualified) (termRetained q)],
   [traceIf (q.incomplete || t.entireQualifiedResidenceOrRegulatoryExemption) "Exception"],
   [traceIf q.incomplete "Incomplete"],[traceIf q.personalResidence "Qualifying personal residence"],
   [traceIf q.regulatoryException "Other regulatory exception"],
   [valueIf q.incomplete 0],[traceIf qualified "Qualified interest"],
   [valueIf (qualified && q.typeOfPayment==.annuity) q.value7520],
   [valueIf (qualified && q.typeOfPayment==.percentageOfAnnualValue) q.value7520],
   [valueIf (qualified && q.typeOfPayment==.fixedRemainder) q.value7520],
   [traceIf term "Term interest rules"],[traceIf term "Deemed trust"],
   [valueIf joint (termChargeable q),traceIf joint "Term holder deemed to acquire and transfer"],
   [traceIf term "Term"],[traceIf life "Life interest"],[traceIf years "Term of years"],
   [traceIf tangible "No substantial effect on remainder"],[traceIf tangible "Zero-value rule displaced"],
   [valueIf tangible q.establishedResaleValue],[valueIf special q.transferredPortion],
   [traceIf (t.recipient != .none) "Family under §2704"]]

structure RestrictedPrice where
  bargainOption : Bool
  restrictsSaleOrUse : Bool
  bonaFideBusiness : Bool
  noFamilyDevice : Bool
  comparableArmsLength : Bool
  restricted : Nat
  withoutProvision : Nat
  deriving Repr, ToJson, FromJson

def priceOverride (p : RestrictedPrice) :=
  Succession.disregard ⟨p.bargainOption || p.restrictsSaleOrUse,p.bonaFideBusiness,p.noFamilyDevice,p.comparableArmsLength⟩

def priceRows2703 (p : RestrictedPrice) : TradeRows :=
  let override := priceOverride p
  let either := p.bargainOption || p.restrictsSaleOrUse
  [[valueIf override p.withoutProvision],[traceIf (override && p.bargainOption) "Below market"],
   [traceIf (override && p.restrictsSaleOrUse) "Restriction"],[valueIf (either && !override) p.restricted],
   [traceIf p.bonaFideBusiness "Business purpose"],[traceIf p.noFamilyDevice "No family underpricing device"],
   [traceIf p.comparableArmsLength "Arm's length comparable"]]

structure Lapse2704 where
  partnership : Bool
  prior : List VotingInterest
  later : List VotingInterest
  votingOrLiquidationLapse : Bool
  similarLapseByRegulation : Bool := false
  death : Bool
  nonlapsingValue : Nat
  postLapseValue : Nat
  recipient : Kin2701
  preventsLiquidationBeyondLaw : Bool
  expires : Bool
  removableByFamily : Bool
  unrelatedCommercialDebt : Bool := false
  legallyMandated : Bool := false
  sameProvisionSubjectTo2703 : Bool := false
  additionalRequiredDisregard : Bool := false
  deriving Repr, ToJson, FromJson

def restriction2704 (x : Lapse2704) : Succession.Restriction :=
  let controls := equityControl x.partnership (fun r => r==.donor || family2704 r != .none)
  ⟨controls x.prior,controls x.later,x.votingOrLiquidationLapse || x.similarLapseByRegulation,
   x.nonlapsingValue,x.postLapseValue,family2704 x.recipient != .none,
   x.preventsLiquidationBeyondLaw && !x.sameProvisionSubjectTo2703,x.expires || x.removableByFamily,x.unrelatedCommercialDebt || x.legallyMandated⟩

def disregard2704 (x : Lapse2704) :=
  let b := restriction2704 x
  Succession.ignoreRestriction b ||
    (x.additionalRequiredDisregard && b.transferToFamily && b.familyControlsBefore)

def liquidationRows2704 (x : Lapse2704) : TradeRows :=
  let b := restriction2704 x
  let controls := b.familyControlsBefore && b.familyControlsAfter
  let on := controls && b.votingLiquidationOrSimilarLapse
  let family := b.transferToFamily
  let k := x.recipient
  let ignore := disregard2704 x
  [[traceIf on "Controlled rights lapse"],[traceIf x.votingOrLiquidationLapse "Voting or liquidation"],
   [traceIf controls "Control retained"],[traceIf on (if x.death then "Gross estate" else "Gift")],
   [valueIf on (Succession.lostRights b)],[valueIf on x.nonlapsingValue],[valueIf on x.postLapseValue],
   [traceIf x.similarLapseByRegulation "Comparable rights"],
   [traceIf ignore "Restrictions test"],[traceIf family "Family recipient"],[traceIf b.familyControlsBefore "Prior control"],
   [traceIf ignore "Disregard liquidation restriction"],[traceIf (Succession.ignoreRestriction b) "Applicable restriction"],
   [traceIf x.preventsLiquidationBeyondLaw "Limits liquidation"],[traceIf b.lapsesOrFamilyCanRemove "Removable or lapsing"],
   [traceIf x.expires "Expires"],[traceIf x.removableByFamily "Removable"],
   [traceIf b.commercialUnrelatedDebtOrRequiredByLaw "Excepted"],[traceIf x.unrelatedCommercialDebt "Commercial financing"],
   [traceIf x.legallyMandated "Required by law"],[traceIf (ignore && x.additionalRequiredDisregard) "Other regulated restriction"],
   [traceIf on "Definitions"],[traceIf b.familyControlsBefore "Control under §2701(b)(2)"],
   [traceIf family "§2704 family"],[traceIf (k==.spouse) "Spouse"],
   [traceIf (k==.ancestor || k==.childLine) "Ancestor or descendant"],[traceIf (k==.sibling) "Sibling"],
   [traceIf (k==.childSpouse || k==.ancestorSpouse || k==.siblingSpouse) "Relative's spouse"],
   [countIf true (x.prior.filter (·.indirect)).length]]

/-- A single subordinate class. Step 1 and other Step 2 values reflect family
    aggregation, excess retained ownership and all applicable price overrides. -/
structure EquityAndTerm where
  valuation : EquityCase
  allFamilyHeldStep1 : Nat
  otherReductionsStep2 : Nat
  unitsTransferred : Nat
  familyUnits : Nat
  totalUnits : Nat
  allowedDiscountStep4 : Nat
  price : RestrictedPrice
  term : Option TermGrant
  lapse : Option Lapse2704
  consideration : Nat
  deriving Repr, ToJson, FromJson

structure EquityGiftResult where
  disregardPrice : Bool
  ordinaryFMV : Nat
  retainedFor2701 : Option Nat
  minimum : Nat
  assignedToTransferredUnits : Nat
  giftValue : Nat
  separateLapseGift : Nat
  separateLapseEstate : Nat
  subsequentGiftIncrease : Nat
  subsequentEstateIncrease : Nat
  deriving Repr, DecidableEq, ToJson

def juniorTransfer (x : EquityAndTerm) : Option EquityGiftResult := do
  let q := x.valuation
  let p := preferredAssessment q.rights
  let active := Succession.specialRetained p
  guard (0<x.unitsTransferred && x.unitsTransferred≤x.familyUnits && x.familyUnits≤x.totalUnits)
  guard (x.lapse.all (fun v => v.recipient==q.rights.transferredTo))
  let shifted := priceOverride x.price || x.lapse.any disregard2704
  let ordinary := if shifted then x.price.withoutProvision else x.price.restricted
  let retained := Succession.specialValue p
  let remaining := x.allFamilyHeldStep1 - x.otherReductionsStep2 - retained
  let floorAmount := if active && q.rights.juniorTransferred then
      DRD.ratio x.unitsTransferred (10*x.totalUnits) (p.totalEquity+p.relevantIndebtedness)
    else 0
  let assigned := if !active then ordinary else max floorAmount
    (DRD.ratio x.unitsTransferred x.familyUnits remaining - x.allowedDiscountStep4)
  if let some t := x.term then
    guard (t.recipient==q.rights.transferredTo && t.transferredPortion==ordinary && t.consideration==0)
  let kept := (x.term.map termRetained).getD 0
  let purchase := if active then min x.consideration (ordinary-kept) else x.consideration
  let gift := if x.term.any (·.incomplete) then 0 else assigned-kept-purchase
  let lapse := (x.lapse.map (fun r => Succession.lostRights (restriction2704 r))).getD 0
  let atDeath := x.lapse.any (·.death)
  let latter := q.subsequent.filter (fun _ => active && p.distributionRight && p.qualifiedPayment)
  let extra ← match latter with | none => pure 0 | some y => increaseDue y
  let forEstate := latter.any (fun y => y.kind==.death)
  return ⟨shifted,ordinary,if active then some retained else none,floorAmount,assigned,gift,
    if atDeath then 0 else lapse,if atDeath then lapse else 0,if forEstate then 0 else extra,if forEstate then extra else 0⟩

def familyAssetsJointRule (k : String) (q : EquityAndTerm) : Option (Resolution EquityGiftResult) := do
  guard (["US:2701","US:2702","US:2703","US:2704"].contains k)
  let result ← juniorTransfer q
  return .onlyWhen true result result

theorem familyAssetsJoint_exact (k : String) (q : EquityAndTerm) (r : EquityGiftResult) :
    resolve (familyAssetsJointRule k) q = some r ↔ permits (familyAssetsJointRule k) q r :=
  prescribed_effect _ _ _

def closeCorporation : RetainedEquity := {
  transferredTo := .childLine, heldBy := .donor, partnership := false, votes := [⟨.donor,false,5000,8000,false⟩],
  receivesDistribution := true, periodicCumulative := true, fixedRate := true,ordinaryDistributionValue := 920000,
  lowestTotalExerciseValue := 900000, juniorTransferred := true,equity := 1000000}

def annuityInTrust : TermGrant := {
  recipient := .childLine,holder := .donor,atLeastAnnual := true,meetsRegulatoryTerms := true,
  typeOfPayment := .annuity, value7520 := 15000, ordinaryRetainedValue := 15000,transferredPortion := 80000}

def paymentTiming (late : Bool) : Subsequent2701 := {
  kind := .transfer, firstTransfer := ⟨2020,3,1⟩, occurred := ⟨2025,5,4⟩,
  payments := [⟨⟨2021,4,15⟩,some ⟨2025,4,if late then 15 else 14⟩,10000,10000,8000⟩],
  initialJuniorValue := 80000,endingJuniorValue := 86000,heldOfClass := 1,totalClass := 4}

def familyLapse : Lapse2704 := {
  partnership := false,prior := closeCorporation.votes,later := [⟨.sibling,true,5000,0,false⟩],
  votingOrLiquidationLapse := true,death := false,nonlapsingValue := 110000,postLapseValue := 80000,
  recipient := .childLine,preventsLiquidationBeyondLaw := true,expires := false,removableByFamily := true}

def valuedFamilyGrant : EquityAndTerm :=
  ⟨⟨closeCorporation,some (paymentTiming true)⟩,1000000,0,10,10,10,0,
    ⟨false,true,true,true,true,40000,80000⟩,some annuityInTrust,some familyLapse,0⟩

theorem payment_just_after_four_years :
    increaseDue (paymentTiming true) = some 1500 ∧ increaseDue (paymentTiming false) = some 0 :=
  by decide +kernel

theorem no_holder_election_defaults_differ :
    (preferredAssessment closeCorporation).qualifiedPayment = true ∧
    (preferredAssessment {closeCorporation with heldBy := .ancestor}).qualifiedPayment = false := by decide +kernel

theorem minimum_survives_term_deduction :
    (juniorTransfer valuedFamilyGrant).map (fun v => (v.minimum,v.giftValue,v.subsequentGiftIncrease)) =
      some (100000,85000,1500) := by decide +kernel

theorem family_lapse_and_sale_separate :
    (juniorTransfer valuedFamilyGrant).map (fun v => (v.disregardPrice,v.ordinaryFMV,v.separateLapseGift)) =
      some (true,80000,30000) ∧
    disregard2704 {familyLapse with sameProvisionSubjectTo2703 := true} = false := by decide +kernel

inductive FamilyAssetQuestions where
  | shares (facts : EquityCase)
  | term (facts : TermGrant)
  | sale (facts : RestrictedPrice)
  | rights (facts : Lapse2704)
  deriving Repr, ToJson, FromJson

def familyAssetsPlan : FamilyAssetQuestions → Plan TradeEffect
  | .shares x => ⟨"US:2701",preferredRows2701 x⟩
  | .term x => ⟨"US:2702",termRows2702 x⟩
  | .sale x => ⟨"US:2703",priceRows2703 x⟩
  | .rights x => ⟨"US:2704",liquidationRows2704 x⟩

abbrev familyAssetsRule := readPlan familyAssetsPlan
theorem familyAssets_cases (k : String) (x : FamilyAssetQuestions) (v : Judgments TradeEffect) :
    resolve (familyAssetsRule k) x = some v ↔ permits (familyAssetsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
