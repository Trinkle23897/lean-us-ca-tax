import TaxLaw.StatePropertyConversions
import TaxLaw.AffordableHousing

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Disposition (Project Purchaser Repossession)

def takeBackRows (x : Repossession) : List Finding :=
  let r := ExchangeGainLaw.repossess true x
  let valid := r.isSome
  let limited := valid && x.yearStart > 19641231
  let bad := valid && x.priorBadDebt > 0
  let g := Disposition.regained true x
  [instructionIf valid "Seller reacquisition.",
   instructionIf valid "The debt is secured by the same sold realty.",
   instructionIf valid "Realty returned in full or partial satisfaction.",
   instructionIf valid "No other seller gain, loss or worthlessness except subdivisions (b) and (d).",
   amountIf valid (x.receiptsOtherThanBuyerDebt-x.alreadyIncludedGain),
   amountIf valid x.receiptsOtherThanBuyerDebt,amountIf valid x.alreadyIncludedGain,
   amountIf limited (x.originalNetSellingPrice-x.originalBasis-x.alreadyIncludedGain-x.reacquiringCost),
   amountIf limited x.alreadyIncludedGain,amountIf limited x.reacquiringCost,
   amountIf limited x.originalNetSellingPrice,amountIf valid g,
   amountIf valid (x.residualDebtBasis+x.priorBadDebt+g+x.reacquiringCost),
   amountIf valid g,amountIf valid x.reacquiringCost,amountIf valid 0,
   instructionIf bad "Restore previously deducted bad debt.",
   amountIf bad x.priorBadDebt,amountIf bad (x.residualDebtBasis+x.priorBadDebt)]

inductive ReinvestmentNotice where
  | cost
  | intent
  | failure
  deriving Repr, DecidableEq, ToJson, FromJson

structure AffordabilitySale where
  project : Project
  lower50079_5 : Bool
  veryLow50105 : Bool
  representedTenants : Nat
  allTenants : Nat
  localOrRegionalAcquisitionPurpose : Bool
  nonprofitCommunityBoardMajorityAndService : Bool
  regionalCharitableHousingOrganization : Bool
  regionalAuthorizedAgency : Bool
  parcelIndex : Nat
  reasonNotified : ReinvestmentNotice
  deriving Repr, ToJson, FromJson

def housingPurchaser (p : AffordabilitySale) : Bool :=
  p.project.verifiedBuyerDefinition &&
    match p.project.purchaser with
    | .tenantRepresentative => p.localOrRegionalAcquisitionPurpose &&
        p.representedTenants ≤ p.allTenants && p.allTenants < 2*p.representedTenants
    | .nonprofit => p.nonprofitCommunityBoardMajorityAndService
    | .unlisted => false
    | _ => true

def assistedProject (p : AffordabilitySale) : Project :=
  {p.project with
    verifiedBuyerDefinition := housingPurchaser p,
    lawfulExistingLowerOrVeryLowIncome :=
      p.project.lawfulExistingLowerOrVeryLowIncome && (p.lower50079_5 || p.veryLow50105)}

def assistedProgramRows (co : Bool) (q : AffordabilitySale) : List Finding :=
  let p := assistedProject q
  let s := Disposition.housingEffects co p
  let r := s.getD ⟨0,0,[],1,[],false,none,false⟩
  let result := fun k => amountIf (s.isSome && p.route == k) r.deferredCA ++
    amountIf (s.isSome && p.route == k) r.recognizedCA
  let buyer := fun k => p.verifiedBuyerDefinition && p.purchaser == k
  let resident := Disposition.residentGroup co p
  let cert := r.residentCertificationDuties
  let duty := instructionIf cert
  let notice := r.minimumAssessmentEnd
  let item := r.basisReductionNumerators[q.parcelIndex]?
  [result .development ++ countIf (p.route == .development) (Disposition.mandatoryYears p),
   result .assistedCondominiums ++ reviewIf (Disposition.sellerPath co p).isNone "Resolve the affordability term if the condominium covenant covers only one of the two statutory periods.",
   result .residents,
   result .residentCondominiums,
   reviewIf s.isNone "Verify buyer, recorded covenant, proceeds, residential tracing and notice.",
   instructionIf p.recordedFederalAssistanceMultifamily "Assisted multifamily rental with recorded federal assistance describing the property.",
   instructionIf (buyer .tenantGroup || buyer .tenantRepresentative) "Tenant group or qualifying majority representative.",
   instructionIf (buyer .nonprofit) "Eligible nonprofit housing corporation with community board and service.",
   instructionIf (buyer .publicAgency) "Authorized local public agency.",
   instructionIf q.regionalCharitableHousingOrganization "Regional or national charitable housing organization.",
   instructionIf q.regionalAuthorizedAgency "Regional or national housing agency.",
   instructionIf (buyer .forProfit) "Qualifying profit-motivated organization or individual.",
   instructionIf q.lower50079_5 "Lower income under HSC §50079.5.",
   instructionIf q.veryLow50105 "Very low income under HSC §50105.",
   instructionIf resident (if co then "Lawful resident of a §23610.5 project." else "Lawful resident of a §17058 project."),
   instructionIf p.condominiumConversion783 "Civil Code §783 condominium interest.",
   shareIf (r.deferredCA > 0 && item.isSome) (item.getD 0) r.denominator ++ reviewIf (r.deferredCA > 0 && item.isNone) "Select a replacement parcel for its cost-proportionate basis reduction.",
   instructionIf r.discloseSaleYear "Apply sale-year disclosure and the special assessment period.",
   optionalDate notice ++ reviewIf (r.discloseSaleYear && notice.isNone) "Four-year assessment floor runs from notice to FTB.",
   amountIf (notice.isSome && q.reasonNotified == .cost) r.qualifyingPrices.sum,
   instructionIf (notice.isSome && q.reasonNotified == .intent) "Notice of intent to leave proceeds unreinvested.",
   instructionIf (notice.isSome && q.reasonNotified == .failure) "Notice of failure to reinvest all proceeds in time.",
   instructionIf notice.isSome "Other limitation rules cannot bar assessment during this period.",
   countIf r.discloseSaleYear p.sold.year ++ instructionIf r.discloseSaleYear "Disclose the full transaction on that return.",
   duty "Department of Housing and Community Development duties.",
   duty "Certify that residents meet the prescribed income definitions.",
   duty "Give FTB the annual listing of certified buyers and sellers with names and identification numbers.",
   duty "Give the purchasing group a copy.",
   duty "Resident purchasing group duties.",
   duty "Supply eligibility documents to the department.",
   duty "Give the seller a certificate copy.",
   duty "Purchasers retain a copy.",
   duty "Seller duties.",
   duty "Obtain the purchasing group's certificate.",
   duty "Retain that copy for tax purposes."]

def housingRedeployment (spent : Bool) : AffordabilitySale :=
  ⟨(Disposition.sampleHousing spent).project,false,false,0,0,false,false,false,false,0,.cost⟩

theorem all_proceeds_needed_for_housing :
    (Disposition.housingEffects true (assistedProject (housingRedeployment true))).map (·.deferredCA) = some 100000 ∧
    (Disposition.housingEffects true (assistedProject (housingRedeployment false))).map (·.deferredCA) = some 0 := by
  decide +kernel
end TaxLaw.CorporateEarningsLaw
