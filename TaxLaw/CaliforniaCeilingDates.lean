import TaxLaw.CompanyBusinessTests
import TaxLaw.CreditAdministration

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open ConstructionLaw (CapVersion Aggregate Item FilmPayment Rulemaking CapClass
  inForce testOf governs checkGroup classify listedOther administration payableK unlocked)

structure StateCreditUnit where
  filing : Aggregate
  testedCredit : Item
  /-- Denied solely by the ceiling after allocation to this credit. -/
  thisDenied : Nat
  earlierExtendingYearsForThisCredit : List Nat
  film : FilmPayment
  agency : Rulemaking
  deriving Repr, FromJson, ToJson

def classification (v : CapVersion) (co : Bool) (x : StateCreditUnit) : Option CapClass :=
  if x.testedCredit.start == x.filing.unit.year &&
      inForce v (testOf x.filing) == some true then
    classify v co x.testedCredit
  else none

def extensionYears (v : CapVersion) (co : Bool) (x : StateCreditUnit) : Option Nat := do
  let g ← checkGroup v x.filing
  if !g.extendUnusedCarry || classification v co x != some .chargeable ||
      x.thisDenied == 0 || x.thisDenied > g.solelyBecauseOfCap then none
  else
    let older := x.earlierExtendingYearsForThisCredit.filter (fun y =>
      y < x.testedCredit.start && ([.oldHalf,.early,.fiveMillion] : List Conform.Era).contains (Conform.era y))
    some (older.eraseDups.length + 1)

def vintageHalfRows (x : StateCreditUnit) : List Finding :=
  let f := x.filing
  let g := checkGroup .half f
  let extended := extensionYears .half true x
  [ optionalAmount (g.map Conform.Capped.current),
    instructionIf (classification .half true x == some .outside && x.testedCredit.sectionNumber == "23623")
      "Full-time hiring credit escapes this limitation.",
    shareIf g.isSome (Conform.aggregateTax f.unit) 2,
    optionalAmount (g.map Conform.Capped.solelyBecauseOfCap),
    countIf extended.isSome (extended.getD 0),
    instructionIf (inForce .half (testOf f) == some false) "Income below $500,000 exempts the taxpayer." ]

def taxUnitCeilings (v : CapVersion) (x : StateCreditUnit) : List Finding :=
  let f := x.filing
  let applied := inForce v (testOf f)
  let g := checkGroup v f
  let a := Conform.capped f.unit
  let one (combined : Bool) :=
    let relevant := combined == f.unit.requiredOrAuthorizedCombined && governs v f.unit.year
    amountIf (relevant && g.isSome) a.aggregateCeiling ++
      amountIf (relevant && g.isSome) a.current ++
      instructionIf (relevant && applied == some false)
        "Suspension waived under the budget trigger of the operative edition." ++
      reviewIf (relevant && applied != some false && g.isNone)
        "Check the annual budget, membership, tax headroom and otherwise allowable credits."
  [one false,one true]

def personalCreditKinds (early : Bool) (v : CapVersion) (x : StateCreditUnit) : List Finding :=
  let k := classification v false x
  let code := x.testedCredit.sectionNumber
  let except (s : String) := instructionIf (k == some .afterBusiness && code == s)
    s!"Section {s} is a listed personal credit."
  [instructionIf (k == some .chargeable) "Chapter 2 business credit subject to the limit.",
   except "17052", except "17052.1"] ++
  (if early then [] else [except "17052.2"]) ++ [except "17052.6"] ++
  (if early then [] else [except "17052.10" ++ except "17052.11"]) ++
  [except "17052.25", except "17053.5", except "17054", except "17054.5",
   except "17054.7", except "17058", except "17061"]

def ceilingAgency (x : StateCreditUnit) : Finding :=
  instructionIf (administration false x.agency).2
    "Government Code Chapter 3.5 does not govern this FTB issuance."

def capDisposition (co extending : Bool) (v : CapVersion) (x : StateCreditUnit) : List Finding :=
  let g := checkGroup v x.filing
  let ext := extensionYears v co x
  [optionalAmount (g.map Conform.Capped.solelyBecauseOfCap)] ++
  (if extending then [countIf ext.isSome (ext.getD 0)] else []) ++
  (if co then [] else [instructionIf (classification v co x == some .afterBusiness)
    "Apply the listed personal credit after limited business credits."])

def exceptionForms (co early laterFixed : Bool) (v : CapVersion) (x : StateCreditUnit) : List Finding :=
  let outside := classification v co x == some .outside
  let how := x.testedCredit.how
  let sales := instructionIf (outside && how == .toQualifiedSales6902_5)
    "Exclude the amount irrevocably applied to qualified sales or use tax."
  let low := instructionIf (outside && x.testedCredit.sectionNumber == "23610.5")
    "The low-income housing credit is excluded."
  let annual := instructionIf (outside && how == .annualRefund)
    "Exclude the annual installment on the qualified-credit election."
  let film := instructionIf (outside && x.testedCredit.start ≥ 2027 &&
    (how == .electedFilmRegular || how == .electedFilmAnnual))
    "Exclude both the use against tax and annual refundable amount under the elected film credit."
  let sale := instructionIf (outside && how == .soldEligiblePart)
    "Exclude the qualifying sold portion."
  (if co then [sales,low] else personalCreditKinds early v x) ++
  (if early then (if co then [] else [sales])
   else if co then [annual,film,sale]
   else if laterFixed then [annual,film,sales,sale]
   else [sales,annual,film,sale])

def capRecoveryRows (co : Bool) (x : StateCreditUnit) : List Finding :=
  taxUnitCeilings .recovery x ++ exceptionForms co true false .recovery x ++
    capDisposition co true .recovery x ++
    [ceilingAgency x, instructionIf (x.filing.unit.year ≥ 2022)
      "The amended end date excludes taxable years beginning in or after 2022."]

def fixedCeilingRows (co : Bool) (x : StateCreditUnit) : List Finding :=
  let v : CapVersion := if x.filing.unit.year < 2027 then .chapter42 else .chapter344
  let late := x.film.year ≥ 2027
  let payable := payableK late x.film
  taxUnitCeilings v x ++ exceptionForms co false true v x ++ capDisposition co true v x ++
    [amountIf (payable.isSome && unlocked late x.film) x.film.heldForFirstEligibleYear,
     amountIf (payable.isSome && x.film.alsoElected3870) (payable.getD 0), ceilingAgency x] ++
    (if co then [] else [countIf (x.filing.unit.year ≥ 2026) 2026]) ++
    [countIf (x.filing.unit.year ≥ 2027) 2027]

def percentageRows (co : Bool) (x : StateCreditUnit) : List Finding :=
  taxUnitCeilings .after2029 x ++ exceptionForms co false false .after2029 x ++
    capDisposition co false .after2029 x ++ [ceilingAgency x]

def ceilingAt (v : CapVersion) (co : Bool) : StateCreditUnit :=
  let f := ConstructionLaw.oneBeforeGroup v
  let y := f.unit.year
  ⟨f,⟨y,if co then "23609" else "17052.12",true,.tax⟩,100,[],
    ConstructionLaw.filmHeld true,⟨true,true,.ruleOrGuidelineOrProcedure⟩⟩

def jointCeilingExample (co : Bool) : StateCreditUnit :=
  let x := ceilingAt .chapter42 co
  { x with filing := (ConstructionLaw.electedUnit false co).tested,
           earlierExtendingYearsForThisCredit := [2024,2024] }

theorem extend_finite_limit_by_actual_years :
    extensionYears .chapter42 true (jointCeilingExample true) = some 2 ∧
    extensionYears .after2029 true (ceilingAt .after2029 true) = none ∧
    ((checkGroup .after2029 (ceilingAt .after2029 true).filing).map Conform.Capped.aggregateCeiling) =
      some 7000000 :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
