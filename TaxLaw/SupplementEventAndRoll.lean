import TaxLaw.CompanyBusinessTests
import TaxLaw.SupplementAuthority
import TaxLaw.EnrollmentAndSmallBills

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California
open ReturnsAndCollectionLaw (resolve)

def intendSupplement (x : Supp.Subject) : List Finding :=
  [instructionIf (Supp.place x) "Recognize value changes promptly under this chapter.",
   instructionIf true "Supplemental procedure and inferences confined to chapter. Preserve regular assessment rules."]

def independentRolls (x : Int × Int × Bool) : List Finding :=
  let follows := !x.2.2
  [instructionIf x.2.2 "Specific provision or context controls.",
   instructionIf follows "Article definitions govern this chapter.",
   instructionIf follows "Apply other division provisions.",
   balanceIf follows (x.1+x.2.1) ++ instructionIf follows "Supplemental tax is additional."]

def propertyOnSupplement (x : Supp.PropertyKind) : List Finding :=
  let fixture := match x with | .separateFixture => true | _ => false
  let monthly := match x with | .newPublicMonthToMonth v => some v | _ => none
  [instructionIf (Supp.propertyIn x) "Include real property and taxable manufactured homes.",
   instructionIf fixture "Omit separately appraised fixtures.",
   optionalAmount monthly ++ instructionIf (monthly.any (· <= 50000)) "Omit this newly created month-to-month public possession."]

def valueForSuppRoll (x : Date × Supp.EventValue) : List Finding :=
  let applicable := x.1.valid && Supp.fiscal x.1 >= 1983
  let removal := match x.2 with | .removal _ => true | _ => false
  let additional := match x.2 with | .physicalConstructionOrDiscovery _ => true | _ => false
  [amountIf applicable (Supp.appraise x.2) ++ dateIf applicable x.1 ++
    instructionIf applicable "Establish new base at actual event using §68 or removal rule when applicable.",
   instructionIf (applicable && removal) "Appraise remainder after structure removal under §51(b).",
   instructionIf (applicable && additional) "Include discovery of previously unknown oil or gas reserves."]

def assessOnCompletion (x : Supp.Construction) : List Finding :=
  let valid := (RealEstateLaw.supplementalTerms "75.12" (.builder x)).isSome
  let report := if valid then Supp.reportBy x else none
  let prior := Supp.presumed x
  let exempt := Supp.noticed x || (prior && !x.presumptionRebutted)
  let rule := instructionIf true
  [optionalDate (if valid then Supp.completion x else none) ++ reviewIf (!valid) "Check actual use, functional readiness and sale dates.",
   instructionIf (valid && !exempt) "Availability or earlier qualifying occupancy controls. Nonoccupancy notice due before or within 30 days of start.",
   instructionIf (valid && prior) "Rebuttable presumption replaces initial notice.",
   countIf (x.parcelsUnderMapAct >= 5) x.parcelsUnderMapAct,
   instructionIf x.recordedMap "Map recorded.",
   instructionIf x.singleFamilyRequiredExceptPublic "Required single-family residential zoning except public facilities.",
   optionalDate (if valid && exempt then x.firstNonIncidentalUseOrLease else none),
   dateIf valid x.functionallyAvailable,
   rule "Apply these definitions.",
   rule "Owner occupancy or use includes lease and rental.",
   rule "Disregard uses incidental to offering transfer including model homes.",
   rule "BOE consults assessors. Blanket postponement to following lien prohibited.",
   rule "Regular January 1 assessment after completion remains available.",
   optionalDate report ++ instructionIf report.isSome "Owner gives mandatory notice within 45 days of earliest listed event.",
   optionalDate x.firstUnrecordedOwnershipSale,
   rule "Rental or lease triggers notice.",
   rule "Owner occupancy or use triggers notice.",
   rule "Consented occupancy or use triggers notice.",
   instructionIf report.isSome "§482 penalty for missing required notice even without request."]

def oldFixtureMovement (x : Date × Bool) : List Finding :=
  let r := resolve (RealEstateLaw.supplementalTerms "75.15") (.fixture x.1 x.2)
  let covered := r == some (.annualReportAndOneProratedBill true)
  let duty := instructionIf covered
  let rule := instructionIf true
  [duty "Annual property statement reports fixture additions, removals, dates and costs outside ownership and completed-structure assessments.",
   rule "1997 reference period March 1 through January 1.",
   rule "From 1998 reference period prior January through January.",
   duty "One net bill at prorated §75.41 rate." ++ instructionIf (x.1.stamp >= 19870801)
     "Separate fixture movement reporting ended August 1, 1987 under AB 297.",
   duty "Collect like other supplemental bills mailed same day.",
   duty "Report only taxable supplemental fixtures.",
   rule "Operative March 1, 1987."]

def enforceableSupplement (q : Supp.Enrollment) :=
  (Supp.enroll q).toOption.filter (fun a => a.inTime && a.authorized)

def supplementDollars (ok : Bool) (x : Option Supp.Portion) : Finding :=
  balanceIf (ok && x.isSome) ((x.map (·.assessmentDollars)).getD 0)

def additionsPerRoll (q : Supp.Enrollment) : List Finding :=
  let r := enforceableSupplement q
  let a := r.bind (·.current)
  let b := r.bind (·.next)
  let two := a.isSome && b.isSome
  let x := q.limit
  let ordinary := !x.penalty503 && !x.communityLandTrust214_18Recapture
  let due := Supp.deadline q.event x
  let rule := instructionIf true
  [supplementDollars two a ++ supplementDollars two b ++ instructionIf two "Two assessments January through May. Include unchanged remainder for partial transfer. Assess construction delta only.",
   supplementDollars (!two) (a.orElse (fun _ => b)) ++ instructionIf (r.isSome && !two) "One assessment June through December at applicable roll value.",
   rule "Net earlier entries against most recent base separately for each affected roll.",
   optionalDate due ++ instructionIf ((Supp.enroll q).toOption.any fun e => !e.inTime) "Enrollment too late. No force or effect." ++ reviewIf (Supp.enroll q).toOption.isNone "Verify prior entries, applicable rolls, event and dates.",
   dateIf (ordinary && !x.penalty504 && !x.unrecordedAnd480or480_3Late) ⟨q.event.year+4,7,1⟩,
   dateIf (ordinary && x.penalty504) ⟨q.event.year+8,7,1⟩,
   dateIf (ordinary && x.unrecordedAnd480or480_3Late) ⟨q.event.year+8,7,1⟩,
   dateIf (x.communityLandTrust214_18Recapture && !x.penalty503) ⟨q.event.year+6,1,1⟩ ++ rule "Community land trust recapture by five years after following lien.",
   instructionIf x.penalty503 "No limitations period.",
   rule "Assessment year starts January 1 at 12:01 a.m.",
   optionalDate (if x.writtenExtensions.isEmpty then none else due) ++ rule "Taxpayer and assessor may successively agree in writing before expiration including for refund or correction."]

def installmentByEntry (x : Option Supp.Portion) : Finding :=
  let p := (x.map (·.taxChangeCents)).getD 0
  shareIf (x.isSome && p >= 0) p.toNat 200 ++
    ratioIf x.isSome ((x.map (·.percentInPPM)).getD 0) 1000000

def supplementalCharge (q : Supp.Enrollment) : List Finding :=
  let entry := enforceableSupplement q
  let now := entry.bind (·.current)
  let next := entry.bind (·.next)
  let first := (now.map (·.ratioPercent)).getD 0
  let second := (next.map (·.ratioPercent)).getD 0
  let split := fun (eventMonth : Nat) =>
    let yes := q.event.month == eventMonth && entry.isSome
    ratioIf yes first 100 ++ ratioIf yes second 100
  let small := fun (a : Option Supp.Portion) => a.any (·.cancellationDiscretion)
  let refund := fun (a : Option Supp.Portion) => centsIf (a.any (fun p => p.taxChangeCents < 0))
    ((a.map (fun p => p.taxChangeCents.natAbs)).getD 0)
  [installmentByEntry now ++ installmentByEntry next ++
    instructionIf entry.isSome "Two equal installments per bill. Use current rate if next unknown.",
   dateIf entry.isSome (ISO.afterMonths {q.event with day := 1} 1),
   split 1,split 2,split 3,split 4,split 5,split 6,
   instructionIf (entry.isSome && q.event.month >= 7) "Presumed August through January. Current roll only.",
   ratioIf (entry.isSome && q.event.month >= 7) first 100,
   instructionIf (small now || small next) "Auditor may cancel bill of $20 or less under §4986.8.",
   refund now ++ refund next ++ instructionIf entry.isSome "Apply §75.43 refund limits to each negative assessment."]

def transmitEnrollment (x : Supp.Enrollment × Bool) : List Finding :=
  let q := x.1
  let both := (enforceableSupplement q).filter (fun _ => x.2)
  let showField := instructionIf both.isSome
  let a := both.bind (·.current)
  let b := both.bind (·.next)
  let base := fun (roll : Option Supp.OnRoll) =>
    balanceIf (both.isSome && roll.isSome) ((roll.map (Supp.mostRecent q.cause)).getD 0)
  let current := fun (roll : Option Supp.OnRoll) =>
    amountIf (both.isSome && roll.isSome) ((roll.map (·.whole)).getD 0)
  let exempt := fun (part : Option Supp.Portion) => centsIf part.isSome ((part.map (·.exemptValueCents)).getD 0)
  let net := fun (part : Option Supp.Portion) =>
    let value := (part.map (fun z => 100*z.assessmentDollars-(z.exemptValueCents : Int))).getD 0
    centsIf part.isSome value.natAbs ++ instructionIf (value < 0) "Negative assessment."
  [showField "Transmit after exemption period expires and processing finishes.",
   showField "Assessee name and known address.",showField "Parcel number or legal description.",
   showField "Rate area.",base q.current ++ base q.next,current q.current ++ current q.next,
   exempt a ++ exempt b,net a ++ net b,dateIf both.isSome q.event]

def changeBeforeJune (june : Bool) := enforceableSupplement (Supp.house june)

theorem end_of_may_removes_prorated_bill_in_june :
    (changeBeforeJune false).map (·.netTaxChangeCents) = some 103000 ∧
    (changeBeforeJune true).map (·.netTaxChangeCents) = some 95000 := by decide +kernel

def builderRentalPeriods (n : Nat) : Supp.Construction :=
  { (Supp.developer n) with firstNonIncidentalUseOrLease := some ⟨2025,6,5⟩ }

theorem fifth_lot_delays_completion_until_rental :
    Supp.completion (builderRentalPeriods 4) = some ⟨2025,5,1⟩ ∧
    Supp.completion (builderRentalPeriods 5) = some ⟨2025,6,5⟩ := by decide +kernel
end TaxLaw.CorporateEarningsLaw
