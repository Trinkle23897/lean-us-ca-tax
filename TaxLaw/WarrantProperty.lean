import TaxLaw.FranchiseRightsAdministration
import TaxLaw.CollectionExempt
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive WarrantAsset where
  | realProperty (ownerResidence principal otherResident rented : Bool)
  | tangiblePersonal (principalHome : Bool)
  | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure WarrantLevy where
  issued : Date
  asset : WarrantAsset
  plannedCCPSale : Bool
  levyCents : Nat
  verifiedTaxDebtCents : Option Nat
  costAnalysisComplete : Bool
  stateSaleCostsCents : Nat
  expectedSaleCents : Nat
  priorClaimsAndExemptCents : Nat
  equityDetermination : Bool
  alternativesConsidered : Bool
  courtOrder : Bool
  otherArticle4ProcedureSatisfied : Bool
  usedByIndividualInBusiness : Bool
  assistantExecutiveOfficerOrDelegateSigned : Bool
  officerFoundOtherAssetsInsufficient : Bool
  otherReachableAssetsCents : Nat
  proceedingCostsCents : Nat
  jeopardyFoundByFTB : Bool
  deriving Repr, ToJson, FromJson
def principalClaim : WarrantAsset → Bool
  | .realProperty _ yes _ _ | .tangiblePersonal yes => yes
  | _ => false
def ownRealHome : WarrantAsset → Bool
  | .realProperty own p _ _ => own || p
  | _ => false
def otherRealHome : WarrantAsset → Bool
  | .realProperty _ _ occupied rented => occupied && !rented
  | _ => false
def businessWarrantAsset (x : WarrantLevy) :=
  x.usedByIndividualInBusiness && match x.asset with
  | .realProperty _ p _ rented => !rented && !p
  | .tangiblePersonal _ => true
  | .other => false
def proceedsAvailable (x : WarrantLevy) :=
  x.expectedSaleCents - x.priorClaimsAndExemptCents - x.stateSaleCostsCents
def sufficientLevyEquity (x : WarrantLevy) := x.equityDetermination && proceedsAvailable x > 0
def warrantInvestigation (x : WarrantLevy) :=
  x.verifiedTaxDebtCents.any (· > 0) && x.costAnalysisComplete && sufficientLevyEquity x && x.alternativesConsidered
def levyOfficerApproval (x : WarrantLevy) :=
  x.assistantExecutiveOfficerOrDelegateSigned && x.officerFoundOtherAssetsInsufficient &&
    x.verifiedTaxDebtCents.any (fun n => x.otherReachableAssetsCents < n+x.proceedingCostsCents)
def smallLevyHome (x : WarrantLevy) :=
  x.levyCents ≤ 500000 && (ownRealHome x.asset || otherRealHome x.asset)
def barredUnder19236 (x : WarrantLevy) :=
  (x.plannedCCPSale && !warrantInvestigation x) || smallLevyHome x ||
    (businessWarrantAsset x && !levyOfficerApproval x && !x.jeopardyFoundByFTB)
def saleBarUnder19236 (x : WarrantLevy) :=
  barredUnder19236 x || (principalClaim x.asset && !(x.courtOrder && x.otherArticle4ProcedureSatisfied))

def warrantPropertyRows (src : String) (x : WarrantLevy) : Plan Effect :=
  let operative := x.issued.valid && x.issued.stamp ≥ 19991010
  let current := operative && x.issued.stamp ≥ 20010101 && x.levyCents > 0
  let sale := current && x.plannedCCPSale
  let small := current && x.levyCents ≤ 500000
  let business := current && businessWarrantAsset x
  let row := directRow
  ⟨src,[
    row current "Check this warrant separately from the notice and other statutory requirements." ++
      row (current && barredUnder19236 x) "Levy barred on these tests." ++
      row (current && saleBarUnder19236 x) "Sale barred on these tests.",
    row (sale && !warrantInvestigation x) "No levy for this sale before FTB completes the property investigation.",
    row sale "All four investigation requirements apply.",
    row sale "Verify taxpayer liability." ++
      [clause (sale && x.verifiedTaxDebtCents.isSome) False (.cents (x.verifiedTaxDebtCents.getD 0))],
    row sale "Compare sale expenses against the liability." ++
      row (sale && x.costAnalysisComplete && x.verifiedTaxDebtCents.any (x.stateSaleCostsCents > ·))
        "Sale expenses exceed the liability.",
    row (sale && sufficientLevyEquity x) "FTB determined there is sufficient equity for net proceeds." ++
      [clause sale False (.cents (proceedsAvailable x))],
    row (sale && !x.alternativesConsidered) "Thoroughly consider alternative collection methods.",
    row small "Apply both real property exemptions for a levy of at most $5,000.",
    row (small && ownRealHome x.asset) "Taxpayer's residence protected from levy.",
    row (small && otherRealHome x.asset) "Another occupant's nonrented residence protected from levy.",
    row current "Investigation alone does not satisfy the following restrictions.",
    row (current && principalClaim x.asset) "Principal home sale requires a court order and compliance with CCP Article 4.",
    row business "Individual business asset requires approval or jeopardy.",
    row (business && levyOfficerApproval x) "Authorized officer or delegate approved the levy in writing.",
    row (business && x.jeopardyFoundByFTB) "FTB found collection in jeopardy." ++
      row (business && x.assistantExecutiveOfficerOrDelegateSigned && !levyOfficerApproval x)
        "Check the required finding that other reachable assets cannot cover the debt and expenses.",
    row operative "Warrant issued on or after the effective date of the adding act." ++
      [clause (operative && !current || !x.issued.valid) False (.review "Check applicable statutory version and positive levy amount.")]]⟩
def residenceWarrant : WarrantLevy :=
  ⟨⟨2025,10,10⟩,.realProperty true true false false,true,500000,some 550000,true,600000,
    55000000,52500000,true,true,false,true,true,false,false,300000,600000,false⟩
theorem mixed_warrant_and_rental :
    let q := residenceWarrant
    barredUnder19236 q ∧ !barredUnder19236 {q with levyCents := 500001} ∧
    saleBarUnder19236 {q with levyCents := 500001} ∧
    !saleBarUnder19236 {q with levyCents := 500001,courtOrder := true} ∧
    !barredUnder19236 {q with asset := .realProperty false false true true} ∧
    barredUnder19236 {q with asset := .realProperty true false false false,levyCents := 500001} := by decide +kernel
theorem business_insufficiency_boundary :
    let q := { residenceWarrant with
      asset := .tangiblePersonal false, assistantExecutiveOfficerOrDelegateSigned := true,
      officerFoundOtherAssetsInsufficient := true, otherReachableAssetsCents := 1150000 }
    barredUnder19236 q ∧ !barredUnder19236 {q with otherReachableAssetsCents := 1149999} ∧
      barredUnder19236 {q with jeopardyFoundByFTB := true, alternativesConsidered := false} := by decide +kernel
end TaxLaw.StateProcedureLaw
