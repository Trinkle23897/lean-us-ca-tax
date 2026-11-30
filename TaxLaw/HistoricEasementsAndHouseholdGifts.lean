import TaxLaw.AppraisalsAndVehicleReceipts

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Charity
open California (Date)

structure EasementEvidence where
  preservation : Option Preservation := none
  federallyListed : Bool := false
  certifiedDistrictBuilding : Bool := false
  protectedEntireExterior : Bool := false
  inconsistentChangesProhibited : Bool := false
  qualifiedForConservationAndPreservation : Bool := false
  enforcementResourcesAndCommitment : Bool := false
  signedUnderPerjury : Bool := false
  appraisal : Bool := false
  photos : Bool := false
  restrictions : Bool := false
  mineralAndAccessReserved : Bool := false
  partnershipOrS : Bool := false
  propertyLastBought : Option Date := none
  partnerLastBought : Option Date := none
  upperPartnershipBought : Option Date := none
  upperPartnerBought : Option Date := none
  spouseOwner : Bool := false
  relative152d2ThroughG : Bool := false
  returnStatement : Bool := false
  furtherInformation : Bool := false
  deriving Repr,ToJson,FromJson

def recordedLand (z : EasementEvidence) := z.preservation.getD (landSample false)
def exteriorEvidence (z : EasementEvidence) :=
  z.protectedEntireExterior && z.inconsistentChangesProhibited &&
  z.qualifiedForConservationAndPreservation && z.enforcementResourcesAndCommitment && z.signedUnderPerjury &&
  z.appraisal && z.photos && z.restrictions

def applicableBuilding (z : EasementEvidence) :=
  let p := recordedLand z
  z.preservation.isSome && historic p.land && !p.tiers.isEmpty && p.tiers.any aboveMultiple

def acquisitionEvidence (z : EasementEvidence) := [z.propertyLastBought,z.partnerLastBought,
    z.upperPartnershipBought,z.upperPartnerBought].filterMap id

def coherentLand (z : EasementEvidence) :=
  let p := recordedLand z
  let dates := acquisitionEvidence z
  z.preservation.isSome && validLand p &&
    (!historic p.land || z.federallyListed || z.certifiedDistrictBuilding) &&
    (!p.land.districtExteriorRestriction || (z.certifiedDistrictBuilding &&
      (p.land.entireExteriorAndNoInconsistentChange && p.land.perjuryAgreementDoneePurposeCapacityCommitment &&
       p.land.appraisalPhotosRestrictionsFiled) == exteriorEvidence z)) &&
    (z.partnershipOrS == !p.tiers.isEmpty) &&
    (!applicableBuilding z || (!missingPreservationReturn p)==(z.returnStatement && z.furtherInformation)) &&
    (dates.isEmpty || (dates.all (·.valid) &&
      (dates.map Date.stamp).max? == (p.tiers.map (·.lastAcquisition.stamp)).max?))

def historicChecks (z : EasementEvidence) : List EstimateLine :=
  let p := recordedLand z
  let doc := applicableBuilding z
  let denied := doc && !(z.returnStatement && z.furtherInformation)
  let a := z.preservation.isSome
  [taxLine denied "Deny historic gift without disclosure",taxLine doc "Statement on contribution-year return",
   taxLine doc "Provide required information",taxLine doc "Pass-through filing requirement",
   taxLine (a && historic p.land) "Certified historic building",taxLine (a && !p.tiers.isEmpty) "Direct or lower-tier contribution",
   taxLine (a && p.tiers.any aboveMultiple) "Over two and a half times relevant basis",
   taxLine (a && z.partnershipOrS) "Apply to S corporations absent contrary guidance"]

inductive HouseholdItem where
  | clothing | household | food | art | jewelry | collection | other
  deriving Repr,DecidableEq,ToJson,FromJson

structure GiftsInKind where
  reproduction : Bool := false
  preparedForDisplay : Bool := false
  containsPart : Bool := false
  preparationCost : Nat := 0
  kind : HouseholdItem := .other
  goodUsedCondition : Bool := false
  excludedMinimalValue : Bool := false
  singleAppraisedItem : Bool := false
  deductionClaimed : Nat := 0
  deriving Repr,ToJson,FromJson

def papersAndNature (g : Gift) (z : EasementEvidence) (u : PropertyUse) (q : GiftsInKind)
    (valuation : ValuationFile) : List EstimateLine :=
  let p := recordedLand z
  let fee := z.preservation.isSome && needsFee false p.land p.claimed
  let rehab := coherentLand z && qualifies p.land && p.buildingValue>0
  let art := q.reproduction && q.preparedForDisplay && q.containsPart
  let household := q.kind==.clothing || q.kind==.household
  let doc := q.singleAppraisedItem && g.qualifiedAppraisalAttached && valuation.expert.any acceptableValuation
  let special := household && q.deductionClaimed>500 && doc
  let denied := !clothes q.goodUsedCondition q.excludedMinimalValue doc q.deductionClaimed
  let daf := g.donorFund
  let org := sponsor g.recipient g.nonIntegratedIII
  [taxUnless fee p.paid500WithFederalReturn "Deny for missing fee" ++ baseLine fee 500,
   baseLine fee p.claimed,taxLine (fee && p.paid500WithFederalReturn) "Use fee to enforce section 170(h)",
   fractionLine rehab (p.fmvContribution*p.credits47LastFive) p.buildingValue,
   baseLine rehab p.credits47LastFive,baseLine rehab p.buildingValue,
   baseLine (art && u.taxidermyByMakerOrPayer) q.preparationCost,taxLine art "Taxidermy property",
   taxLine q.reproduction "Animal representation",taxLine q.preparedForDisplay "Prepared for display",
   taxLine q.containsPart "Contains animal part",
   taxLine (household && denied) "Deny household item",
   taxUnless (household && q.excludedMinimalValue) special "Excluded low-value property",
   taxLine special "Single appraisal exception",taxLine household "Apply household goods rules",
   taxLine (q.kind==.household) "Household furnishing or similar",
   taxLine (!household && q.kind != .other) "Excepted from household items",
   taxLine (q.kind==.food) "Food",taxLine (q.kind==.art) "Art or antique",
   taxLine (q.kind==.jewelry) "Jewelry or gems",taxLine (q.kind==.collection) "Collection",
   taxLine (household && valuation.throughPartnershipOrS) "Test entity, deny partner or shareholder",
   taxUnless (isMoney g.item) g.federal.moneyBankOrDoneeRecord "Deny without dated donee and amount record",
   taxLine (daf && advisedProof false true org g.federal) "Fund-specific evidence satisfied",
   taxLine (daf && org) "Eligible sponsor",taxLine (daf && !sponsor g.recipient false) "Excluded category of sponsor",
   taxLine (daf && g.nonIntegratedIII) "Exclude non-integrated Type III",
   taxLine (daf && timely g.federal && g.federal.donorFundControlStatement) "Exclusive legal control acknowledged"]

def conservationTests (z : EasementEvidence) : List EstimateLine :=
  let p := recordedLand z
  let a := z.preservation.isSome
  let d := p.land
  let ok := coherentLand z
  let interest := d.interest != .other
  let entity := d.organization != .other
  let purpose := d.purpose
  let (openLand,view,policy,benefit) := match purpose with
    | .openSpace x y b => (true,x,y,b)
    | _ => (false,false,false,false)
  let t := fun (b : Bool) => taxLine (a && b)
  let hist := historic d || (purpose matches .historicLand)
  let outside := d.districtExteriorRestriction
  let district := a && outside
  let ext := fun (b : Bool) => taxLine (district && b)
  [baseLine ok (conservationAllowance false p) ++ missingEstimate (a && !ok) "Reconcile exterior, tier and historic evidence",
   t interest "Eligible realty",t entity "Eligible recipient",t d.protectedForeverExclusively "Exclusive purpose",
   t interest "Qualified interest",t (d.interest==.wholeExceptQualifiedMineral) "Whole except qualified minerals",
   t (d.interest==.remainder) "Remainder",t (d.interest==.perpetualUseRestriction) "Perpetual use restriction",
   t entity "Qualified organization",t (d.organization==.governmentOrPublicVI) "Government or publicly supported",
   t (entity && d.organization != .governmentOrPublicVI) "Section 501(c)(3) charity",
   t (d.organization==.charity509a2) "Section 509(a)(2)",t (d.organization==.charity509a3ControlledByEither) "Controlled supporting organization",
   t (conservationPurpose purpose) "Eligible conservation purpose",
   t (purpose matches .recreationOrEducationOfGeneralPublic) "Public recreation or education",
   t (purpose matches .relativelyNaturalHabitat) "Habitat",t openLand "Open space",
   t view "Scenic public enjoyment",t policy "Delineated government policy",t benefit "Significant public benefit",
   t hist "Historic preservation",taxUnless district (exteriorEvidence z) "Disallow district exterior restriction",
   ext d.entireExteriorAndNoInconsistentChange "Restriction sufficient",ext z.protectedEntireExterior "Entire exterior",
   ext z.inconsistentChangesProhibited "No inconsistent changes",ext z.signedUnderPerjury "Perjury agreement",
   ext z.qualifiedForConservationAndPreservation "Qualified donee purposes",ext z.enforcementResourcesAndCommitment "Enforcement commitment",
   ext d.appraisalPhotosRestrictionsFiled "Return attachments",ext z.appraisal "Qualified appraisal",ext z.photos "Exterior photos",
   ext z.restrictions "All restrictions",t (z.federallyListed || z.certifiedDistrictBuilding) "Certified structure",
   t z.federallyListed "National Register",t z.certifiedDistrictBuilding "Registered district and Interior certification",
   t hist "Test certification at transfer or extended filing deadline",
   t true "Perpetuity and surface mineral rules",t d.protectedForeverExclusively "Protected in perpetuity",
   taxUnless (a && d.retainedMineralAndSurfaceMiningPossible) d.separatedEstatesMiningNegligible "Mineral reservation blocks deduction",
   t d.separatedEstatesMiningNegligible "Separated ownership and negligible mining",
   t z.mineralAndAccessReserved "Qualified mineral interest",t z.mineralAndAccessReserved "Subsurface minerals",
   t z.mineralAndAccessReserved "Right of access"]

def passThroughTests (z : EasementEvidence) : List EstimateLine :=
  let p := recordedLand z
  let a := coherentLand z && z.partnershipOrS
  let t := taxLine a
  let relevant := (p.tiers.head?.map (·.relevantBasis.sum)).getD 0
  let agedAll := p.tiers.all fun tier => !aboveMultiple tier || aged tier p.date
  let fam := p.tiers.any fun tier => aboveMultiple tier && family false tier
  let after := fun (d : Option Date) => quarterDate (a && d.isSome) (ISO.afterMonths (d.getD p.date) 36)
  [taxUnless (a && p.tiers.any aboveMultiple) (!exceedsPreservationCap false p) "Disqualify conservation contribution",
   t "Apply each tier separately",baseLine a relevant,t "Modified partnership basis",
   t "Measure immediately before contribution",t "Disregard section 752",t "Partnership makes prescribed adjustments",
   taxLine (a && agedAll) "Over-limit tiers satisfy three-year test",
   after z.propertyLastBought,after z.partnerLastBought,taxLine (a && p.tiers.length>1) "Check upper-tier dates",
   after z.upperPartnershipBought,after z.upperPartnerBought,
   taxLine (a && fam) "Apply family exception at qualifying tiers",t "Family ownership definition",
   taxLine (a && z.spouseOwner) "Spouse",taxLine (a && z.relative152d2ThroughG) "Specified relative",
   taxLine (a && historic p.land) "Historic building exception, test separate return disclosure",
   t "Apply to S corporations absent contrary guidance",t "Secretary must prescribe implementing guidance",
   t "Require reporting including partner modifications",t "Prevent avoidance"]

theorem declined_control_statement :
    AnnualTaxLaw.substantiation false (fundGift false) = false ∧
    AnnualTaxLaw.substantiation true (fundGift false) = true := by decide

end TaxLaw.IncomeDeductionsLaw
