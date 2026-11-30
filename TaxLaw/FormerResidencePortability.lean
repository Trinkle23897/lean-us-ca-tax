import TaxLaw.PortableDwellingValue

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California
open ReturnsAndCollectionLaw (resolve)

structure FormerRelocation where
  beforeApril2021 : Replacement.Legacy
  added : Option Replacement.Added := none
  takeBack : Option Replacement.Rescind := none
  countyAdopted : Option Date := none
  qualifiedParkCorrectionNotice : Option Date := none
  deriving Repr, ToJson, FromJson

def adoptionExtension (x : FormerRelocation) :=
  let old := x.beforeApril2021
  let m := old.x.move
  !old.localCounty && old.continuedToOwnReplacement && x.countyAdopted.any (fun d =>
    d.valid && ISO.within d 36 m.filed && (ISO.afterMonths m.acquired 36).stamp < d.stamp &&
      old.dulyAdoptedCountyOptInFrom.any (fun start => start.valid && start.stamp <= m.acquired.stamp))

def parkCorrectionExtension (x : FormerRelocation) :=
  let old := x.beforeApril2021
  let m := old.x.move
  old.continuedToOwnReplacement && x.qualifiedParkCorrectionNotice.any (fun date =>
    date.valid && (ISO.afterMonths m.acquired 36).stamp < date.stamp && ISO.within date 36 m.filed)

def claimOnOldReplacement (x : FormerRelocation) : Option Realty.Award := do
  let q := x.beforeApril2021
  let m := q.x.move
  guard (m.originalOwnedOccupiedExemptOn.valid && m.originalOwnedOccupiedExemptOn.stamp <= m.sold.stamp &&
    q.dulyAdoptedCountyOptInFrom.all (fun d => d.valid && d.stamp >= 19881109) &&
    x.countyAdopted.all (fun d => d.valid && d.stamp <= m.filed.stamp))
  let .move award .. ← resolve (RealEstateLaw.baseRelief "69.5") (.relocate q) | none
  if let some takeBack := x.takeBack then
    guard (takeBack.granted.valid && takeBack.delivered.valid &&
      takeBack.granted.stamp >= m.filed.stamp && takeBack.granted.stamp <= takeBack.delivered.stamp)
    if Replacement.rescind takeBack then return .unavailable
  return award

def saleUnderPriorRules (x : FormerRelocation) : List Finding :=
  let old := x.beforeApril2021
  let m := old.x.move
  let result := claimOnOldReplacement x
  let allowed := result.isSome && result != some .unavailable
  let immediate := result == some .retroactive
  let rule := instructionIf true
  let optIn := instructionIf (!old.localCounty)
  let spouse := old.spouseLivesTogether && !old.remainingCommunitySpousesSeparate
  let disability := m.severelyPermanentlyDisabled || (spouse && old.spouseSeverelyPermanentlyDisabled)
  let age := m.ageAtSale >= 55 || (spouse && old.spouseAgeAtSale >= 55)
  let reversal := x.takeBack
  let cancelled := result.isSome && reversal.any Replacement.rescind
  let extra := adoptionExtension x || parkCorrectionExtension x
  let effective := if m.sold.stamp >= m.acquired.stamp then m.sold else m.acquired
  let late := (result.bind lateTransferYear).isSome
  [amountIf allowed m.originalAdjustedBase ++ instructionIf (Replacement.prop19Move m) "Apply Proposition 19." ++ instructionIf (result == some .unavailable) "No current relief." ++ reviewIf (result.isNone && !Replacement.prop19Move m) "Verify prior-law dates and evidence.",
   instructionIf (!old.localCounty && Replacement.countyOld old) "Receiving county opt-in.",
   optIn "Consult affected local agencies.",
   optIn "Require Article XIII A §2(a) and all statutory conditions.",
   optIn "Accept original county assessor valuations.",
   optIn "Ordinance must operate at least five years.",
   optionalDate old.dulyAdoptedCountyOptInFrom ++ optIn "Effective date may predate adoption but cannot precede November 9, 1988.",
   rule "Apply all eligibility tests.",
   dateIf true m.originalOwnedOccupiedExemptOn,
   instructionIf (m.originalOwnedOccupiedExemptOn == m.sold || old.exemptAtCalamity || Realty.inWindow m.originalOwnedOccupiedExemptOn m.acquired) "Owner and exempt-eligible occupant on sale, calamity, or within two years of replacement.",
   instructionIf (age || disability) "Eligible claimant or resident spouse at sale.",
   instructionIf m.occupiesEligibleReplacementAtFiling "Own and occupy eligible replacement when filing.",
   instructionIf (Realty.inWindow m.sold m.acquired) "Sale within two years of acquisition or completion including homesite.",
   instructionIf old.localCounty "Entire replacement within original county.",
   countIf true m.priorAgeOrDisabilityTransfers ++ instructionIf (disability && old.disabledAfterPriorAgeRelief) "Subsequent permanent disability exception." ++ rule "BOE quarterly report of grantees and identifying information.",
   rule "Cover special housing forms.",
   rule "Cooperative unit or lot.",
   rule "Manufactured home or home and land including resident park share.",
   rule "Limit original park land to residential pro rata portion.",
   rule "Limit destination park land to residential pro rata portion.",
   rule "Apply subdivision (d).",
   rule "Joint tenant, tenant in common, community owner or present trust beneficiary.",
   rule "One joint replacement suffices despite other coowners’ ineligibility.",
   instructionIf (old.sameUnitCompetesAndSeparate && old.chosenByAgreement) "Coowners separately replacing agree on one claimant.",
   instructionIf old.remainingCommunitySpousesSeparate "Separate community purchases require personally eligible spouse and agreement if both qualify by age.",
   rule "Consider different original dwelling units separately.",
   rule "Reset original base on sale.",
   instructionIf (m.saleReassessableAtFullCash || old.eligibleOldReplacementTreatmentOfSale) "Reappraisal or qualifying replacement under §§69, 69.3 or 69.5.",
   rule "File certified representations and proof.",
   rule "Names and required identifiers of claimant and spouse.",
   rule "Age declaration under penalty of perjury or disability evidence.",
   instructionIf disability "Licensed physician certification of disability-related move. Sworn purpose creates rebuttable presumption.",
   instructionIf disability "Alternatively substantiate relief of disability financial burden with rebuttable sworn-purpose presumption.",
   rule "Addresses and available parcel numbers.",
   dateIf true m.sold ++ dateIf true m.acquired,
   rule "Certify replacement principal occupancy at claim.",
   dateIf true (ISO.afterMonths m.acquired 36) ++ rule "Subject to (k) or (m).",
   instructionIf late "Accept claim prospectively.",
   countIf late m.filed.year,
   amountIf late m.originalAdjustedBase ++ rule "Adjust replacement value.",
   instructionIf late "Apply §51 inflation.",
   instructionIf late "Add subsequent construction.",
   rule "Apply definitions.",
   instructionIf age "Includes attaining age 55 on sale.",
   amountIf true m.originalAdjustedBase,
   rule "Index to later replacement and keep base years.",
   rule "Replacement includes reasonable residential homesite, lease, land contract and park share. Separate multiunit dwellings.",
   rule "Corresponding original home and homesite rules."] ++
    transferBands m ++
  [rule "Use later purchase or completion except subsequent work.",
   amountIf true m.replacementFullCash,
   amountIf true m.originalAdjustedFullCash,
   rule "Index original sale-based value through replacement.",
   rule "Use required prior market before qualifying unreconstructed calamity with adjustments.",
   instructionIf m.saleForConsideration "Ownership change for consideration.",
   instructionIf (allowed && old.recordOwnerSpouse) "Count spouse of record as claimant for future claims.",
   rule "Require exemption eligibility.",
   rule "Natural persons including present trust beneficiary.",
   instructionIf disability "Apply §74.3(b) disability definition.",
   rule "Damage exceeds half of land or improvements separately including permanent access impairment.",
   dateIf immediate effective,
   dateIf immediate m.sold,
   dateIf immediate m.acquired,
   rule "Use date of new construction if later.",
   instructionIf immediate "Cancel or refund excess.",
   rule "Apply chapter 3.5 overriding §75.10 including replacement preceding sale."] ++
    laterBuildingTreatment immediate m x.added ++
  [instructionIf cancelled "Claim rescinded.",
   instructionIf (reversal.any (·.signedOriginalFiledWithSameAssessor)) "Signed notice by original claimant delivered to granting assessor.",
   instructionIf (reversal.any (·.beforeCheckFirstPaymentOrDelinquency)) "Notice before first refund, payment or controlling delinquency date.",
   optionalDate (if cancelled then reversal.bind Replacement.escapeFrom else none) ++ instructionIf (cancelled && reversal.any Replacement.specialRescind) "Vacated within 90 days of filing and notice within six years after grant. Required escape or supplemental assessment includes §506 interest.",
   instructionIf (reversal.any (·.feePaidReasonable)) "Include reasonable statutory fee.",
   rule "Same-county threshold November 6, 1986.",
   rule "Intercounty threshold November 9, 1988 and ordinance date.",
   rule "Disability threshold June 6, 1990.",
   rule "§69 replacement rule from October 20, 1991 and 1991–92.",
   instructionIf (adoptionExtension x) "Timely within three years of adoption after deeply retroactive ordinance.",
   instructionIf (parkCorrectionExtension x) "Timely within three years of notice of §62.1(b)(4) correction for long-held replacement.",
   instructionIf (!old.continuedToOwnReplacement) "Subdivision (k) unavailable after disposal.",
   countIf (allowed && extra) m.filed.year ++ instructionIf (allowed && extra) "No refund or cancellation before filing.",
   instructionIf old.claimedOnExpiredOrdinanceInError "Bar escape for erroneous grant under expired intercounty ordinance.",
   rule "Chapter 613 of 2001 amendments.",
   rule "Apply to same-county replacement from November 6, 1986.",
   rule "Intercounty from ordinance application and November 9, 1988.",
   rule "Disability replacements from June 6, 1990.",
   countIf (allowed && old.subsectionKExtraWindowOrM) m.filed.year ++ rule "Under (m) no prefiling refund or cancellation.",
   claimPrivacy old.x.inspection,
   rule "Apply later amendments at 2012–13 lien."]

def originalAndReplacement (april : Bool) : FormerRelocation :=
  let m : Realty.Move := ⟨⟨2020,12,1⟩,if april then ⟨2021,4,1⟩ else ⟨2021,3,31⟩,⟨2021,5,1⟩,
     true,true,true,⟨2020,12,1⟩,true,55,false,none,0,120000,400000,420000⟩
  { beforeApril2021 := ⟨⟨m,true,true,false,false,true,.party⟩,false,0,false,false,false,
      false,true,none,false,false,false,false,false,true,false⟩ }

def revokeEarlierMove (days : Nat) : FormerRelocation :=
  { (originalAndReplacement false) with
    takeBack := some ⟨true,true,false,some days,⟨2021,7,1⟩,⟨2025,3,1⟩,true⟩ }

theorem rescission_requires_vacating_within_ninety_days_for_extended_period :
    claimOnOldReplacement (revokeEarlierMove 90) = some .unavailable ∧
    claimOnOldReplacement (revokeEarlierMove 91) = some .retroactive := by decide +kernel
end TaxLaw.CorporateEarningsLaw
