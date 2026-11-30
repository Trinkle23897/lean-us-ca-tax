import TaxLaw.CorporationTaxVocabulary

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
structure ArticleDate where
  dates : Conform.Dates
  principalSection : Nat
  withinDecimalSuffix : Bool
  deriving Repr, ToJson, FromJson

def estimatedAmendment (z : ArticleDate) : Bool :=
  let s := z.principalSection
  let between := fun a b : Nat => a ≤ s && (s < b || (s == b && !z.withinDecimalSuffix))
  between 19023 19027 || (s == 19136 && !z.withinDecimalSuffix) || between 19142 19151

def operativeInPart10_2 (x : ArticleDate) : Option Bool :=
  let d := x.dates
  if !Conform.validDates d then none
  else some (d.specificRule.getD (if estimatedAmendment x then d.actEffective.year < d.taxableYearStarts.year
    else Conform.effective false d))

def procedureAmendment (x : ArticleDate) : List Finding :=
  let a := operativeInPart10_2 x
  let d := x.dates
  let general := a.isSome && d.specificRule.isNone
  let estimates := estimatedAmendment x
  let tax := Conform.taxDate false d
  [instructionIf (a == some true) "The act applies." ++
    instructionIf (a.isSome && d.specificRule.isSome) "Use the specific operative rule." ++
    reviewIf a.isNone "Check tax-year and effective dates.",
   dateIf (general && tax && !estimates) ⟨d.actEffective.year,1,1⟩,
   dateIf (general && estimates) ⟨d.actEffective.year+1,1,1⟩,
   dateIf (general && !estimates && !tax) d.actEffective]

def estimateEnactment (s : Nat) : ArticleDate :=
  ⟨⟨⟨2025,10,1⟩,⟨2025,1,1⟩,⟨2025,12,31⟩,false,true,none⟩,s,false⟩

theorem estimate_amendment_waits_one_year :
    operativeInPart10_2 (estimateEnactment 19142) = some false ∧
    operativeInPart10_2 (estimateEnactment 19152) = some true := by decide +kernel

def relatedToPart10_2 (p : String × Bool) : List Finding :=
  let set := ["BPC 9891 ff.","Corp. 1502, 2204-2206, 6210, 6810, 8210, 8810",
    "Corp. 2104, 191(d)","Gov. 15700-15702.1","RTC Part 10",
    "RTC Part 10.5","RTC Part 10.7","RTC Part 11"]
  let named := fun (k : Nat) => set[k]? == some p.1
  [instructionIf (set.contains p.1) "Expressly listed related law.",
   instructionIf (named 0) "Tax preparers.",
   instructionIf (named 1) "Corporate officer statement penalty.",
   instructionIf (named 2 && p.2) "Foreign lending institution limited to §191(d) activities is excluded from Part 10.2.",
   instructionIf (named 3) "Franchise Tax Board.",
   instructionIf (named 4) "Personal income tax.",
   instructionIf (named 5) "Senior citizens' property tax assistance and postponement.",
   instructionIf (named 6) "Taxpayers' Bill of Rights.",
   instructionIf (named 7) "Corporation tax."]
end TaxLaw.CorporateEarningsLaw
