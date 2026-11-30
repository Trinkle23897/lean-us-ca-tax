import TaxLaw.PersonalTaxParticipants
import TaxLaw.FederalRateYears

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open California (Date)

-- Particular rules can change the vintage, the election or a single
-- limitation. A vintage date alone does not establish legal effect.
structure StateIRCUse where
  enactment : Conform.Test
  debt1984Sections41through44or172 : Bool := false
  finalOrTemporaryRegulation : Bool := false
  conflictsWithStateLawOrFTBRule : Bool := false
  election : Option Conform.Election := none
  federalLimitationYears : Option Nat := none
  usedForAGILimit : Bool := false
  currentOrFormerRDP : Bool := false
  agi17072 : Int := 0
  actualFederalAGI : Int := 0
  federalAGIWithSpousalTreatmentAndStateFilingStatus : Option Int := none
  refersToSubtitleOrChapter : Bool := false
  operative : Option Date := none
  inoperative : Option Date := none
  references501 : Bool := false
  specific501Override : Bool := false
  deriving Repr, ToJson, FromJson

def controllingAGI (x : StateIRCUse) : Option Int :=
  if !x.usedForAGILimit then some x.agi17072
  else if x.currentOrFormerRDP then x.federalAGIWithSpousalTreatmentAndStateFilingStatus
  else some x.actualFederalAGI

theorem separate_agi_sources (x : StateIRCUse) :
    controllingAGI {x with usedForAGILimit := false} = some x.agi17072 ∧
    controllingAGI {x with usedForAGILimit := true, currentOrFormerRDP := false} = some x.actualFederalAGI ∧
    controllingAGI {x with usedForAGILimit := true, currentOrFormerRDP := true} =
        x.federalAGIWithSpousalTreatmentAndStateFilingStatus := ⟨rfl,rfl,rfl⟩

def defaultIRCReferences (x : Conform.Test) : List EstimateLine :=
  let y := Conform.readVersion false x
  let used := y == .appliesSubjectToModifications
  let s := Conform.specified x
  let standard := x.specific == .ordinary
  let disregard (f : Conform.Reference) :=
    taxUnless (x.reference == f && (Conform.prelim x).isNone) (x.specific == .speciallyAdopted)
      "Omit the referenced provision."
  [taxLine used "Apply the incorporated version with California modifications." ++
     taxLine (y == .tooRecent) "This enactment is later than the specified date." ++
     taxLine (y == .specialBar || y == .notIncorporated || y == .wrongPeriod) "This provision does not apply here." ++
     missingEstimate (y == .checkVersion || y == .specialDateRequired)
       "Confirm incorporation, operative period, special rules and dates.",
   quarterDate (standard && s.isSome && x.yearBegins.valid) (s.getD x.yearBegins),
   taxLine (used && x.kind == .relatedUncodified) "Apply the related uncodified provision to the same taxable years.",
   taxLine (used && x.kind == .sunset107_16) "Use EGTRRA §901 in the federal manner and years.",
   taxLine (used && x.kind == .corrective101_508) "Apply the declaratory 1990 corrections and repeals as federally specified.",
   taxLine (y == .omittedReference) "Omit this reference, subject to specific state rules.",
   disregard (.electingSmallBusiness false) ++ taxLine (used && x.reference == .electingSmallBusiness true)
      "Part 11 Chapter 4.5 permits this reference.",
   disregard .disc,disregard .personalHolding,disregard .foreignPersonalHolding,disregard .foreignTrust,disregard .foreignTaxesOrCredit,
   disregard .earned911,disregard (.foreignCorporation false) ++
     taxLine (used && x.reference == .foreignCorporation true) "Retain §367.",
   disregard .federalCreditOrCarry,disregard .nonresidentAlien,disregard .personalExemption151,
   disregard .generationSkipping2601,disregard .estate2001or2101]

def conformingChoiceRows (x : StateIRCUse) : List EstimateLine :=
  let t := x.enactment
  let used := Conform.readVersion false t == .appliesSubjectToModifications
  let debt := t.kind == .debt98_369or99_121
  let tooEarly := debt && t.yearBegins.valid && t.yearBegins.year < 1987
  let e := x.election.getD (Conform.electionExample false)
  let possible := x.election.isSome && e.allowedHere
  let choice := Conform.decided e
  let was := possible && e.correspondingFederalProvisionApplies && e.choiceForPeriodBeforeBecomingSubject
  [taxLine (tooEarly && x.debt1984Sections41through44or172) "The 1984 debt provisions are inapplicable.",
   taxLine (tooEarly && !x.debt1984Sections41through44or172) "PL 99-121 debt provisions are inapplicable.",
   taxLine (debt && used && !tooEarly) "Apply to the same obligations and in the same manner as federally.",
   taxUnless (used && x.finalOrTemporaryRegulation) x.conflictsWithStateLawOrFTBRule
     "Apply the federal regulation.",
   taxLine possible "State election procedure applies.",
   taxUnless (possible && e.properUS && e.correspondingFederalProvisionApplies)
      (!choice.regularFederalTreatmentDeemed) "Deem the federal treatment elected here.",
   taxLine (possible && choice.mustSupplyRequestedCopy) "Furnish the requested copy to the FTB.",
   taxLine (possible && e.differentTreatmentRequested && Conform.mayChange e)
      "A timely separate filing in the prescribed manner is required." ++
     taxLine (possible && choice.distinctTreatmentAllowed) "Separate treatment is allowed.",
   taxUnless (was && e.properUS) e.distinctExpresslyAuthorized "Pre-entry federal choice binds under the applicable parts.",
   taxUnless (was && !e.properUS) e.distinctExpresslyAuthorized "Pre-entry non-election bars a separate state election.",
   taxLine was "The authorizing federal provision applies here.",
   taxLine (possible && e.mode != .election) "Use the election rules for this application or consent."]

def stateModificationRows (x : StateIRCUse) : List EstimateLine :=
  let t := x.enactment
  let used := Conform.readVersion false t == .appliesSubjectToModifications
  let year := Conform.specified t
  let on (d : Option Date) := quarterDate
      (used && d.any (fun a => a.valid && year.any (fun e => e.stamp ≤ a.stamp))) (d.getD t.yearBegins)
  let amount (f : Bool) := [clause (used && f && (controllingAGI x).isSome) False
    (.signedDollars ((controllingAGI x).getD 0) : Effect)]
  [numbers (used && x.federalLimitationYears == some 3) 4,
   taxLine used "Apply the state construction rules to the incorporated section or regulation.",
   amount (!x.usedForAGILimit),
   amount (x.usedForAGILimit && !x.currentOrFormerRDP),
   amount (x.usedForAGILimit && x.currentOrFormerRDP) ++
     missingEstimate (used && (controllingAGI x).isNone) "Recompute federal AGI as spouses or former spouses using the state filing status.",
   taxLine (used && x.refersToSubtitleOrChapter) "Substitute Part 10.",
   taxLine used "Apply IRC §7806 construction.",
   on x.operative,on x.inoperative,
   taxLine used "Account for terminology, effective dates and substitution of FTB for Secretary where appropriate.",
   taxUnless (used && x.references501) x.specific501Override "Include RTC §23701 in the reference.",
   taxLine used "Apply state modifications to the specific provision cited."]

def personalIncorporation (x : StateIRCUse) : List EstimateLine :=
  defaultIRCReferences x.enactment ++ conformingChoiceRows x ++ stateModificationRows x

def enteringCA (separateChoice : Bool) : StateIRCUse :=
  {enactment := ⟨⟨2025,1,1⟩,⟨2024,3,1⟩,some true,some true,.codified,.ordinary,.ordinary⟩,
   election := some (Conform.electionExample separateChoice), federalLimitationYears := some 3,
   usedForAGILimit := true,currentOrFormerRDP := true,agi17072 := 72000,actualFederalAGI := 73000,
   federalAGIWithSpousalTreatmentAndStateFilingStatus := some 148000}

def defaultActRows (t : Conform.Dates) : List EstimateLine :=
  let ok := Conform.validDates t
  let tax := Conform.taxDate false t
  let effective := Conform.effective false t
  [taxLine (ok && effective) "The act applies to these facts." ++
     taxLine (ok && t.specificRule.isSome) "The specific operative rule controls." ++
     missingEstimate (!ok) "Check act, year and occurrence dates.",
   quarterDate (ok && tax && t.specificRule.isNone) ⟨t.actEffective.year,1,1⟩,
   quarterDate (ok && !tax && t.specificRule.isNone) t.actEffective]

structure PreReformBasis where
  carryEntitlement : Bool
  carryDollars : Nat
  priorYearsRemaining : Option Nat
  acquisitionYear : Nat
  basisUnderAcquisitionLaw : Nat
  adjustmentsUnderPreviousLawThrough1986 : Int
  adjustmentsUnderNewLawFrom1987 : Int
  deriving Repr, ToJson, FromJson

def priorLawRows (x : PreReformBasis) : List EstimateLine :=
  let eligible := x.acquisitionYear < 1987
  let a := x.adjustmentsUnderPreviousLawThrough1986
  let b := x.adjustmentsUnderNewLawFrom1987
  let adjusted := x.basisUnderAcquisitionLaw + a + b
  [baseLine x.carryEntitlement x.carryDollars,
   numbers (x.carryEntitlement && x.priorYearsRemaining.isSome) (x.priorYearsRemaining.getD 0) ++
     taxLine (x.carryEntitlement && x.priorYearsRemaining.isNone) "Preserve the original carryover period.",
   baseLine eligible x.basisUnderAcquisitionLaw ++ baseLine (eligible && adjusted ≥ 0) adjusted.toNat ++
     missingEstimate (eligible && adjusted < 0) "Reconcile basis adjustments and floors.",
   [clause eligible False (.signedDollars a)],[clause eligible False (.signedDollars b)]]

def relatedToPIT (showLinks : Bool) : List EstimateLine :=
  [taxLine showLinks "Related authorities include these seven sets of provisions.",
   taxLine showLinks "Business and Professions Code §§9891 ff., tax preparers.",
   taxLine showLinks "Part 10.2 (§18401), administration.",taxLine showLinks "Part 10.5 (§20501), property tax assistance.",
   taxLine showLinks "Part 10.7 (§21001), taxpayer rights.",taxLine showLinks "Part 11 (§23001), corporation tax.",
   taxLine showLinks "Government Code §§15700–15702.1.",taxLine showLinks "Business and Professions Code §§7464.5 ff."]

def cpiSeriesRows (p : Nat × Bool) : List EstimateLine :=
  [taxUnless (p.1 < 1984) p.2 "California CPI-U, old series.",
   taxUnless (p.1 ≥ 1984) p.2 "California CPI-U with rental-equivalence homeownership."]

end TaxLaw.IncomeDeductionsLaw
