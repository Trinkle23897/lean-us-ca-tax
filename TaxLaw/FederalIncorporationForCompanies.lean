import TaxLaw.CorporationTaxVocabulary
import TaxLaw.WordsAdoptedFromCongress

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)
open ConstructionLaw (WhichTaxable Regulation Term meaningOfIncome translated replaces periodLimit)
open Conform (Test Election Reference specified readVersion decided mayChange)

structure IncorporatedCompanyRule where
  test : Test
  debtAct1984Sections41To44Or172 : Bool := false
  regulation : Option Regulation := none
  choice : Option Election := none
  federalStatuteOfLimitationsYears : Option Nat := none
  income : WhichTaxable
  reference : Term
  begins : Option Date := none
  ends : Option Date := none
  deriving Repr, FromJson, ToJson

def versionCompanyRows (x : IncorporatedCompanyRule) : List Finding :=
  let t := x.test
  let result := readVersion true t
  let applies := result == .appliesSubjectToModifications
  let s := specified t
  let skipped := result == .omittedReference
  let disregarded (k : Reference) := instructionIf (skipped && t.reference == k)
    "Omit the unincorporated federal reference."
  let debt := t.kind == .debt98_369or99_121
  let before := debt && t.yearBegins.valid && t.yearBegins.year<1987
  let e := x.choice.getD (Conform.electionExample false)
  let available := x.choice.isSome && e.allowedHere
  let prior := available && e.correspondingFederalProvisionApplies && e.choiceForPeriodBeforeBecomingSubject
  let action := decided e
  let meaning := meaningOfIncome x.income
  let term := translated true x.reference
  let date (a : Option Date) := dateIf
    (applies && a.any (fun d => d.valid && s.any (·.stamp ≤ d.stamp))) (a.getD t.yearBegins)
  [dateIf (s.isSome && t.yearBegins.valid && (t.specific == .ordinary ||
       s.any (fun d => t.specific == .enactedThrough d))) (s.getD t.yearBegins) ++
     instructionIf applies "Apply this enactment with California modifications." ++
     instructionIf (result == .tooRecent || result == .notIncorporated ||
       result == .specialBar || result == .wrongPeriod) "Exclude this enactment from the current calculation." ++
     reviewIf (result == .checkVersion || result == .specialDateRequired)
       "Resolve scope, enactment, effective period and specific adoption.",
   instructionIf (applies && t.kind == .relatedUncodified) "Apply to the same periods as the incorporated provisions.",
   instructionIf (applies && t.kind == .sunset107_16) "Apply the federal EGTRRA sunset in the same manner and periods.",
   instructionIf (applies && t.kind == .corrective101_508) "Use the declaratory 1990 corrections and repeals.",
   instructionIf skipped "Omit the listed reference unless specifically provided otherwise.",
   disregarded .disc, disregarded .fsc, disregarded .personalHolding, disregarded .foreignPersonalHolding,
   disregarded .foreignTrust, disregarded .foreignTaxesOrCredit, disregarded .federalCreditOrCarry,
   instructionIf (before && x.debtAct1984Sections41To44Or172) "Exclude the listed 1984 debt rules.",
   instructionIf (before && !x.debtAct1984Sections41To44Or172) "Exclude PL 99-121 debt provisions.",
   instructionIf (debt && !before && applies) "Use the federal treatment of the same obligations.",
   instructionIf (applies && x.regulation.any replaces) "Apply the nonconflicting final or temporary regulation.",
   instructionIf available "State election procedure applies.",
   instructionIf (available && action.regularFederalTreatmentDeemed) "Deem the proper federal election made here.",
   instructionIf (available && action.mustSupplyRequestedCopy) "Supply the requested copy to the FTB.",
   instructionIf (available && mayChange e && e.differentTreatmentRequested)
      "File a timely separate election as prescribed." ++
    instructionIf (available && action.distinctTreatmentAllowed) "Separate treatment is allowed.",
   instructionIf (prior && e.properUS && !e.distinctExpresslyAuthorized) "Pre-entry federal election binds here.",
   instructionIf (prior && !e.properUS && !e.distinctExpresslyAuthorized)
     "Pre-entry non-election bars a separate state election.",
   instructionIf prior "The corresponding federal authorization applies.",
   instructionIf (available && e.mode != .election) "Apply the election rules to this application or consent.",
   countIf (applies && x.federalStatuteOfLimitationsYears.isSome)
       (periodLimit (true,x.federalStatuteOfLimitationsYears.getD 0)),
   instructionIf applies "Apply the state construction rules.",
   balanceIf (applies && Conform.companyChapters x.income.underPart) (meaning.getD 0),
   balanceIf (applies && x.income.underPart == .ch4 && x.income.articleTwo) (meaning.getD 0),
   countIf (applies && term == some (.thisPart 11)) 11,
   instructionIf applies "Apply IRC §7806.",
   date x.begins,date x.ends,
   instructionIf applies "Account for state terminology and effective dates." ++
      instructionIf (applies && term == some .franchiseTaxBoard) "Substitute FTB for Secretary.",
   instructionIf (applies && term == some .includesBank23039) "Include a §23039 bank.",
   instructionIf (applies && term == some .also23701) "Include RTC §23701.",
   instructionIf applies "Include all state modifications to the specific provision."]

structure Pre1987Corporation where
  carryEntitlement : Option Nat
  yearsLeft : Option Nat
  acquired : Nat
  basisUnderThatLaw : Nat
  olderAdjustments : Int
  newerAdjustments : Int
  testYear : Nat
  deriving Repr, FromJson, ToJson

def olderCorporationRows (x : Pre1987Corporation) : List Finding :=
  let carry := x.carryEntitlement.isSome
  let eligible := (Conform.preserved true (.basis x.acquired x.testYear)).isSome
  let base := x.basisUnderThatLaw+x.olderAdjustments+x.newerAdjustments
  [optionalAmount x.carryEntitlement,
   countIf (carry && x.yearsLeft.isSome) (x.yearsLeft.getD 0) ++
     instructionIf carry "Carry the credit, excess contribution or loss for the original period.",
   amountIf eligible x.basisUnderThatLaw ++ amountIf (eligible && base≥0) base.toNat ++
     reviewIf (eligible && base<0) "Check timing, floors and basis amounts.",
   balanceIf eligible x.olderAdjustments, balanceIf eligible x.newerAdjustments,
   instructionIf (Conform.preserved true (.alternativeMinimumTax x.testYear) == some .taxOnPreferences)
     "Read alternative minimum tax as tax on preference income."]

def midyearEnactment (explicit : Bool) : IncorporatedCompanyRule :=
  { test := ⟨⟨2025,1,1⟩,⟨2025,7,4⟩,some true,some true,.codified,.ordinary,
              if explicit then .speciallyAdopted else .ordinary⟩,
    reference := .corporation true, income := ⟨.ch2,false,50000,0⟩ }

theorem special_adoption_and_foreign_sales :
    readVersion true (midyearEnactment false).test = .tooRecent ∧
    readVersion true (midyearEnactment true).test = .appliesSubjectToModifications ∧
    Conform.omitted true .fsc = true ∧ Conform.omitted false .fsc = false :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
