import TaxLaw.ReviewEvidence
import TaxLaw.CoverageGaps

namespace TaxLaw.HealthEvidence
open Lean CodeConstructionLaw ReviewEvidence
open California (Date)

/-- ACA §1301(a). Exchange certification and the §1302 benefits
    package include applicable statutory exceptions. -/
structure Plan where
  currentCertificationEachExchange : Bool
  essentialBenefitsPackage : Bool
  licensedAndInGoodStandingEveryState : Bool
  agreesSilverAndGoldEachExchange : Bool
  agreesSamePremiumAcrossChannels : Bool
  meetsSecretaryAndExchangeRules : Bool
  includedMultiStatePlan : Bool
  deriving Repr, ToJson, FromJson

def qualified (p : Plan) :=
  p.includedMultiStatePlan || (p.currentCertificationEachExchange && p.essentialBenefitsPackage &&
    p.licensedAndInGoodStandingEveryState && p.agreesSilverAndGoldEachExchange &&
    p.agreesSamePremiumAcrossChannels && p.meetsSecretaryAndExchangeRules)

structure Premium where
  individualMarketOnly : Bool
  exchangePlanAssumedAllYear : Plan
  lowestExchangeBronzeInRatingAreaCents : Nat
  hypotheticalAllowable36BCents : Nat
  hypotheticalTitle25SubsidyCents : Nat
  householdIncomeAfterSalaryReductionAddbackCents : Nat
  deriving Repr, ToJson, FromJson

def assistance (x : Premium) := x.hypotheticalAllowable36BCents + x.hypotheticalTitle25SubsidyCents
def contribution (x : Premium) := x.lowestExchangeBronzeInRatingAreaCents - assistance x

def premium (x : Premium) : List (Norm Effect) :=
  let q := qualified x.exchangePlanAssumedAllYear
  [clause True False (.finding "Qualified plan for the assumed full year" q),
   clause x.individualMarketOnly (!q) (.units "annual assistance in cents" (assistance x)),
   clause x.individualMarketOnly (!q) (.cents (contribution x)),
   clause x.individualMarketOnly (!q) (.finding "Unaffordable under the 2025 rule"
     (Mandated.unaffordable x.householdIncomeAfterSalaryReductionAddbackCents (contribution x)))]

def bronze : Premium := ⟨true,⟨true,true,true,true,true,true,false⟩,610000,230000,16000,5000000⟩

theorem subsidy_boundary :
    contribution bronze = 364000 ∧ !Mandated.unaffordable 5000000 (contribution bronze) ∧
    Mandated.unaffordable 5000000 (contribution {bronze with hypotheticalTitle25SubsidyCents := 15999}) ∧
    !qualified {bronze.exchangePlanAssumedAllYear with agreesSamePremiumAcrossChannels := false} :=
  by decide +kernel

/-- Presence and accuracy flags suffice. No names or identifiers are inputs. -/
structure Person where
  nameReported : Bool
  tinReported : Bool
  permittedBirthDateSubstitution2017 : Bool
  allCoverageDatesReported : Bool
  deriving Repr, ToJson, FromJson

structure ReturnData where
  applicableEntityProvidedMEC : Bool
  employmentSponsorWithReportingCarrier : Bool
  primaryAddress : Bool
  primary : Person
  otherCoveredPersons : List Person
  rosterComplete : Bool
  ftbPrescribedFormAndAdditionalInformation : Bool
  prescribedFederalFormAndOtherInformation2017 : Bool
  healthInsurance : Bool
  exchangeStatusAndRequiredAdvancesReported : Bool
  employerGroupInsurance : Bool
  employerIdentifiersPremiumAndRequired45RInfo : Bool
  deriving Repr, ToJson, FromJson

def identifiers (federal : Bool) (x : ReturnData) :=
  x.primaryAddress && x.rosterComplete && (x.primary :: x.otherCoveredPersons).all fun p =>
    p.nameReported && p.allCoverageDatesReported &&
      (p.tinReported || (federal && p.permittedBirthDateSubstitution2017))

def stateContents (x : ReturnData) :=
  identifiers false x && x.ftbPrescribedFormAndAdditionalInformation

def frozenContents (x : ReturnData) :=
  identifiers true x && x.prescribedFederalFormAndOtherInformation2017 &&
    (!(x.healthInsurance || x.employerGroupInsurance) || x.exchangeStatusAndRequiredAdvancesReported) &&
    (!x.employerGroupInsurance || x.employerIdentifiersPremiumAndRequired45RInfo)

def contents (x : ReturnData) : List (Norm Effect) :=
  let required := x.applicableEntityProvidedMEC && !x.employmentSponsorWithReportingCarrier
  [clause x.applicableEntityProvidedMEC x.employmentSponsorWithReportingCarrier
     (.duty "File the coverage information return with FTB."),
   clause required False (.finding "Prescribed state contents under §61005(c)" (stateContents x)),
   clause required False (.finding "Equivalent §6055 contents as of December 15, 2017" (frozenContents x)),
   clause required False (.finding "Meets the alternative content requirements" (stateContents x || frozenContents x))]

def familyReport : ReturnData :=
  ⟨true,false,true,⟨true,true,false,true⟩,[⟨true,false,true,true⟩],true,true,true,true,true,true,true⟩

theorem content_alternatives :
    !stateContents familyReport ∧ frozenContents familyReport ∧
    !frozenContents {familyReport with employerIdentifiersPremiumAndRequired45RInfo := false} ∧
    ((contents {familyReport with employmentSponsorWithReportingCarrier := true}).map judge)[0]? =
      some .excepted := by decide +kernel

/-- Each flag marks a month without a covered day or another gap-breaking
    exemption. At most three months on either side can change a short-gap
    determination. The return year always has twelve entries. -/
structure Gap where
  priorOctoberThroughDecember : Option (List Bool)
  januaryThroughDecember : List Bool
  followingJanuaryThroughMarch : Option (List Bool)
  deriving Repr, ToJson, FromJson

def carry (x : Gap) :=
  (((x.priorOctoberThroughDecember.getD []).reverse).takeWhile id).length

def selected (x : Gap) :=
  let absent := x.januaryThroughDecember ++ x.followingJanuaryThroughMarch.getD []
  (Mandated.firstGap (carry x) absent).filter (·.fromZero < 12)

def gap (x : Gap) : List (Norm Effect) :=
  let now := x.januaryThroughDecember
  let firstLength := (now.takeWhile id).length
  let valid := now.length == 12 && !x.priorOctoberThroughDecember.any (·.length != 3) &&
    !x.followingJanuaryThroughMarch.any (·.length != 3)
  let needPrior := x.priorOctoberThroughDecember.isNone && firstLength > 0 && firstLength ≤ 3
  let span := selected x
  let needNext := x.followingJanuaryThroughMarch.isNone && span.any (·.untilZero == 12)
  let ready := valid && !needPrior && !needNext
  [clause True False (.right "FTB may prescribe collection rules for periods crossing taxable years."),
   clause (!valid) False (.conflict "Supply twelve months and three months per available boundary."),
   clause (valid && (needPrior || needNext)) False (.missing "Adjacent-year months may change the first qualifying period.")] ++
    (List.range 12).map fun i =>
      clause (ready && now[i]? == some true) (!(span.any (·.at i)))
        (.units "month exempt from the penalty under §61023" (i+1))

def crossing : Gap :=
  ⟨some [false,false,true],[true,true,false,false,false,false,false,false,true,false,false,false],none⟩

theorem three_across_years :
    selected crossing = some ⟨0,2,1⟩ ∧
    selected {crossing with priorOctoberThroughDecember := some [false,true,true]} = some ⟨8,9,0⟩ ∧
    selected ⟨none,List.replicate 11 false ++ [true],some [true,true,true]⟩ = none :=
  by decide +kernel

end TaxLaw.HealthEvidence
