import TaxLaw.CompanyBusinessTests
import TaxLaw.ReplacementRights
import TaxLaw.AmountReplaced
import TaxLaw.ExchangeOfClaims
import TaxLaw.AnnualReportingOnExchange
import TaxLaw.SellerTakingBackProperty

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
def corporateRealOnly (t : Disposition.Transition) : List Finding :=
  let r := ExchangeGainLaw.restricted true t
  [instructionIf (r == some true) "Apply the TCJA real-property limitation." ++
    reviewIf r.isNone "Verify dates of both transfers.",
   instructionIf (r.isSome && max t.oldTransfer t.newReceipt > 20190110) "Completed after January 10, 2019.",
   instructionIf (r == some false) "Grandfather if transfer or receipt occurred by January 10, 2019."]

def companyIssuesShares (x : Disposition.OwnStock × Bool) : List Finding :=
  let r := ExchangeGainLaw.own true x
  [instructionIf r.isSome "No corporate gain or loss on own stock, option or futures event.",
   instructionIf r.isSome "Apply the basis provisions of §§24552–24554."]

def outsideStateStatement (x : Disposition.Tracking) : List Finding :=
  let a := ExchangeGainLaw.report x
  let form := a.map (·.1)
  [instructionIf (form == some .exchange) "File Form 3840 for the initial exchange." ++
    instructionIf (form == some .annual) "Continue annual reporting of the remaining California deferred amount." ++
    instructionIf (form == some .finalStatement) "Submit the final statement explaining recognition." ++
    reviewIf a.isNone "Check dates of exchange and final recognition.",
   instructionIf (a.any (·.2)) "Both required filings are missing. FTB may estimate net income and propose assessment under §19087.",
   instructionIf a.isSome "Reporting standards are exempt from Government Code Chapter 3.5.",
   instructionIf (x.exchangeTaxableYearStart ≥ 20140101) "Within the reporting period."]

def missingStateStatement (both : Bool) :=
  {ExchangeGainLaw.stillOwn with failedAlsoRequiredReturn := both}

theorem assessment_needs_both_missing :
    (ExchangeGainLaw.report (missingStateStatement true)).map (·.2) = some true ∧
    (ExchangeGainLaw.report (missingStateStatement false)).map (·.2) = some false := by decide +kernel

abbrev OrdinaryTaking := (Disposition.Conversion × Disposition.Bought) × Option ReplacementLaw.Early

def inKindAndOldTerms (q : OrdinaryTaking) : List Finding :=
  let (e,p) := q.1
  let direct := ReplacementLaw.inKind true (e,p)
  let old := q.2.bind ReplacementLaw.before1953
  let use := ReplacementLaw.covered true e && Disposition.involuntary e.reason
  [instructionIf (use || old.isSome) "Compulsory or involuntary conversion.",
   amountIf (direct == some true) 0 ++
    instructionIf (direct == some true) "No gain recognized on equivalent property.",
   optionalAmount old ++ reviewIf (q.2.isSome && old.isNone) "Check pre-1953 cash event and prompt expenditures.",
   instructionIf (ReplacementLaw.ready p && p.stock && Disposition.control80 p)
     "Both the voting and nonvoting control tests hold."]

def replacementCostHere (v : Disposition.MoneyEvent) : List Finding :=
  let x := v.event
  let a := ReplacementLaw.proceeds true v
  let ok := a.isSome
  let prior := v.buys.filter (fun p => p.date.stamp < x.disposed.stamp && !p.heldAtDisposition)
  let stock := v.buys.any (·.stock)
  [optionalAmount (a.map (·.recognized)) ++ reviewIf (!ok) "Check post-1952 disposal, first gain year, program and purchase costs.",
   optionalAmount (a.map (fun r => r.acceptedCosts.sum)) ++ optionalAmount (a.map (·.deferred)),
   countIf ok prior.length ++ instructionIf (ok && !prior.isEmpty) "Exclude prior acquisitions not retained at disposition.",
   countIf ok (v.buys.filter (!·.costBasisPurchasedToReplace)).length,
   countIf ok (ReplacementLaw.opened x),
   dateIf ok (ReplacementLaw.finish true x false) ++ dateIf (ok && stock) (ReplacementLaw.finish true x true),
   optionalDate (x.laterDateGranted.filter (fun _ => ok)),
   instructionIf (ok && v.buys.any (·.personalTransmissionOrStorageByNonprofitWaterUtility))
     "Water transmission or storage personal property qualifies as similar."]

abbrev ReplacementNotice := Bool × Option California.Date

def assessmentAfterConversion (s : ReplacementNotice) : List Finding :=
  let d := (s.2.filter (fun x => s.1 && x.valid)).map
    (fun x => Disposition.floorOnAssessment true ⟨true,x⟩)
  [instructionIf s.1 "§24944 election in force.",
   optionalDate d ++ reviewIf (s.1 && d.isNone) "The four-year floor needs prescribed notice of replacement or nonreplacement.",
   instructionIf d.isSome "Through that period assess any deficiency attributable to the conversion gain despite an otherwise applicable bar."]

structure CostOfReplacement where
  directProperty : Bool
  originalBasis : Nat
  moneyNotReinvested : Nat
  signedRecognized : Int
  within24943b : Bool
  qualifiedCosts : List Nat
  parcelIndex : Nat
  deferred : Nat
  controllingStock : Option Rebuilding.Target
  deriving Repr, ToJson, FromJson

def conversionBasisRows (x : CostOfReplacement) : List Finding :=
  let direct := x.directProperty
  let carry := (x.originalBasis : Int)-x.moneyNotReinvested+x.signedRecognized
  let ok := !direct && x.within24943b && x.deferred ≤ x.qualifiedCosts.sum
  let selected := x.parcelIndex < x.qualifiedCosts.length
  let b := Disposition.basisByCost x.qualifiedCosts x.deferred
  let inside := x.controllingStock.filter (fun t => ok && x.qualifiedCosts.length == 1 &&
    t.votesTotal > 0 && t.votes ≤ t.votesTotal && t.nonvotingShares ≤ t.singleNonvotingClassTotal &&
    5*t.votes ≥ 4*t.votesTotal && 5*t.nonvotingShares ≥ 4*t.singleNonvotingClassTotal)
  let reduced := inside.map (fun t => Rebuilding.reduces t x.deferred (x.qualifiedCosts.sum-x.deferred))
  [instructionIf true "Apply §1033(b) under the state substitutions.",
   balanceIf (direct && carry ≥ 0) carry ++ reviewIf (direct && carry < 0) "Check carryover basis.",
   shareIf (ok && selected) (b.2[x.parcelIndex]?.getD 0) b.1 ++
     reviewIf (!direct && !(ok && selected)) "Check the express §24943(b) reference and cost allocation.",
   optionalAmount (reduced.map (·.total)) ++
     instructionIf reduced.isSome "Reduce similar assets, depreciable assets and other assets in sequence, pro rata in each class." ++
     reviewIf (x.controllingStock.isSome && inside.isNone) "Verify the literal reference and controlling stock basis."]

def weatherSalesRows (p : Disposition.Weather) : List Finding :=
  let r := ReplacementLaw.countAnimals p
  [countIf r.isSome (Disposition.animalCount p),
   countIf (r.isSome && p.federalAssistance) 4,
   instructionIf (r.any (·.2.2)) "FTB may extend for conditions continuing more than three years."]

def propertyTakenRows (q : (Disposition.Conversion × Disposition.Bought) × Disposition.Display) : List Finding :=
  let x := q.1.1
  let p := q.1.2
  let d := q.2
  let e := ReplacementLaw.panel true d
  let same := Disposition.condemned true x && !p.stock
  let three := same && x.disposed.stamp > 19761231
  [instructionIf (same && p.likeKindOrAdRealInterestHeldForBusinessOrInvestment) "Like-kind productive or investment property qualifies.",
   instructionIf p.stock "Control stock excluded from the expanded rule.",
   instructionIf (x.disposed.stamp > 19601231) "Disposition after 1960.",
   instructionIf (e == some true) "Outdoor display treated as realty." ++
     reviewIf e.isNone "Verify the election and §24356.2 reference.",
   instructionIf (d.revokeRequested && !d.agencyConsent) "Revocation requires FTB consent.",
   instructionIf d.rigidPermanentPublicAd "Rigid permanent public advertising display.",
   instructionIf (e == some true && same && p.likeKindOrAdRealInterestHeldForBusinessOrInvestment)
     "Replacement real-property interest need not be identical.",
   countIf three 3, instructionIf three "Three-year period for qualifying post-1976 dispositions."]

structure DisasterAndGovernmentPurchase where
  homeOrContents : Bool
  unscheduledContents : Bool
  businessProperty : Bool
  federallyDeclaredAndRelated : Bool
  parties : Disposition.Kin
  hazardOrMicrowave : ReplacementLaw.Program
  operativeHistoricalReferenceEstablished : Bool
  deriving Repr, ToJson, FromJson

def specialConversionRows (q : DisasterAndGovernmentPurchase) : List Finding :=
  let disaster := q.federallyDeclaredAndRelated
  let home := disaster && q.homeOrContents
  let kind := match q.hazardOrMicrowave with
    | .hazard .. => 3
    | .microwave .. => 2
    | _ => 0
  let program := ReplacementLaw.voluntary false q.hazardOrMicrowave
  let applies := (program == some true) && q.operativeHistoricalReferenceEstablished
  let involuntary := fun (k : Nat) =>
    instructionIf (kind == k && applies) "Treat as an involuntary conversion under the identified historic provision." ++
    reviewIf (kind == k && (!q.operativeHistoricalReferenceEstablished || program.isNone))
      "Verify historical §1033 lettering, incorporation date and program."
  [instructionIf (home && q.unscheduledContents) "Exempt insurance proceeds for unscheduled home contents." ++
     instructionIf (home && !q.unscheduledContents) "Pool principal residence and contents. Four-year period." ++
     instructionIf (disaster && q.businessProperty) "Any qualifying tangible business property may replace it.",
   instructionIf (Disposition.forbidden q.parties) "Related party purchase barred." ++
     instructionIf q.parties.portionBoughtFromUnrelatedDuringPeriod "Pass through the qualifying unrelated purchase.",
   involuntary 2, involuntary 3]
end TaxLaw.CorporateEarningsLaw
