import TaxLaw.EstateValuationElection
namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw Succession
open California (Date)

inductive LandGrantor where
  | decedent | family2032Ae2 | executor | trusteeIncludedInEstate | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure LandDebt where
  incurredBuying : Nat
  butForBeforePurchase : Nat
  foreseeableButForAfter : Nat
  extensionsRenewalsOrRefinancing : Nat
  deriving Repr, ToJson, FromJson
def acquisitionOutstanding (d : LandDebt) :=
  d.incurredBuying + d.butForBeforePurchase + d.foreseeableButForAfter + d.extensionsRenewalsOrRefinancing

/-- Land and rights are the portions belonging to this estate.
    Financing amounts are unpaid at death and mutually exclusive.
    Qualifying amounts exclude consideration at contribution. -/
structure ConservedLand where
  domestic : Bool
  decedentOr2032AFamilyThroughoutThreeYears : Bool
  entityAttributionBP : Option Nat
  grantedBy : LandGrantor
  contributed : Date
  perpetualQualified170hAndNonhistoricPurpose : Bool
  forbidsCommercialRecreationAboveDeMinimis : Bool
  unrestrictedWhenGranted : Nat
  retainedDevelopmentWhenGranted : Nat
  easementWhenGranted : Nat
  considerationWhenGranted : Nat
  inGrossEstate : Nat
  currentRetainedDevelopment : Nat
  section2055fAmount : Nat
  chapterOneDeductionAllowed : Bool
  financing : LandDebt
  deriving Repr, ToJson, FromJson

structure LandElection where
  death : Date
  dueWithExtensions : Date
  electedOnReturn : Option Date
  otherGrossProperty : Nat
  unlistedAndNoSaleComparables : Bool
  listedIndustryComparisonsConsidered : Bool
  otherParcels : List ConservedLand
  parcel : ConservedLand
  /-- Rights proposed for permanent extinction. The corresponding
      §2001 tax is separately determined on both appraisals. -/
  allLivingOwnersSignedAndAttached : Option Date
  implemented : Option Date
  soldOn : Option Date
  evaluatedThrough : Date
  foregoneTaxOnCoveredRightsCents : Nat
  deriving Repr, ToJson, FromJson

def madeLandElection (x : LandElection) :=
  x.death.valid && x.dueWithExtensions.valid &&
    x.electedOnReturn.any (fun d => d.valid && x.death.stamp ≤ d.stamp && d.stamp ≤ x.dueWithExtensions.stamp)
def eligibleCharityLand (x : LandElection) (p : ConservedLand) :=
  if p.contributed.stamp > x.death.stamp &&
      (p.chapterOneDeductionAllowed || p.contributed.stamp > x.dueWithExtensions.stamp)
  then 0 else p.section2055fAmount
def estateEasement (x : LandElection) (p : ConservedLand) : Easement :=
  let valid := madeLandElection x && p.grantedBy != .other &&
    p.contributed.valid && x.electedOnReturn.any (fun d => p.contributed.stamp ≤ d.stamp) &&
    p.perpetualQualified170hAndNonhistoricPurpose && p.forbidsCommercialRecreationAboveDeMinimis
  ⟨valid,p.domestic,p.decedentOr2032AFamilyThroughoutThreeYears,p.entityAttributionBP,
    p.unrestrictedWhenGranted-p.retainedDevelopmentWhenGranted,p.easementWhenGranted-p.considerationWhenGranted,
    p.inGrossEstate,eligibleCharityLand x p + p.currentRetainedDevelopment + acquisitionOutstanding p.financing⟩

def parcelsForU (x : LandElection) :=
  (x.parcel :: x.otherParcels).map (estateEasement x)
def grossAfterU (x : LandElection) :=
  x.otherGrossProperty + ((parcelsForU x).map (·.valueInGrossEstate)).sum - maximumU (parcelsForU x)
def hadRightsAgreement (x : LandElection) :=
  eligibleLand (estateEasement x x.parcel) &&
    x.allLivingOwnersSignedAndAttached.any (fun d => d.valid && d.stamp ≤ x.dueWithExtensions.stamp)
def implementBy (x : LandElection) :=
  let last := later x.death 24
  firstDate last (x.soldOn.getD last)
def extraRightsTax (x : LandElection) : Option Nat := do
  guard (x.evaluatedThrough.valid && x.death.valid && x.evaluatedThrough.stamp ≥ x.death.stamp &&
    x.implemented.all Date.valid && x.soldOn.all (fun d => d.valid && x.death.stamp ≤ d.stamp))
  if !hadRightsAgreement x then return 0
  let endDay := implementBy x
  if x.implemented.any (fun d => d.stamp ≤ endDay.stamp && d.stamp ≤ x.evaluatedThrough.stamp) then return 0
  guard (endDay.stamp < x.evaluatedThrough.stamp)
  return x.foregoneTaxOnCoveredRightsCents
def rightsPayDate (x : LandElection) :=
  let next := later (implementBy x) 6
  later ⟨next.year,1,31⟩ (next.month-1)

/-- Schedule U line 11 displayed to three decimals. This secondary
    comparison uses nearest-thousandth; the statute test above keeps
    the fraction through the percentage-point rounding step. -/
def printedUPercentage (e : Easement) :=
  let d := e.netUnrestrictedAtContribution
  let shown := (1000*e.easementAtContribution + d/2)/d
  if eligibleLand e && d > 0 then 40-2*((300-shown+9)/10) else 0

def conservationRows (x : LandElection) : List EstimateLine :=
  let p := x.parcel
  let d := p.financing
  let e := estateEasement x p
  let c := eligibleLand e
  let g := p.grantedBy
  let debt := acquisitionOutstanding d
  let compare := printedUPercentage e != percentLand e
  let agreement := hadRightsAgreement x
  let tax := extraRightsTax x
  [baseLine true (grossAfterU x),
   missingEstimate (x.unlistedAndNoSaleComparables && !x.listedIndustryComparisonsConsidered)
     "Consider listed companies in the same or similar businesses in valuing the securities.",
   baseLine (madeLandElection x) (maximumU (parcelsForU x)),baseLine c (landDiscount e),baseLine c 500000,
   numbers c (percentLand e) ++ numbers (c && compare) (printedUPercentage e) ++
    missingEstimate (c && compare) "Resolve unrounded statutory fraction and Schedule U three-decimal presentation.",
   taxLine false "Paragraph (3) repealed.",
   baseLine c debt,taxLine (debt > 0) "Debt measure at death.",
   taxLine (debt > 0) "Debt-financed land.",baseLine c debt,
   baseLine c d.incurredBuying,baseLine c d.butForBeforePurchase,baseLine c d.foreseeableButForAfter,
   baseLine c d.extensionsRenewalsOrRefinancing,baseLine c p.currentRetainedDevelopment,
   installmentLine agreement x.foregoneTaxOnCoveredRightsCents,quarterDate agreement (implementBy x),
   quarterDate agreement (later x.death 24),quarterDate (agreement && x.soldOn.isSome) (x.soldOn.getD x.death),
   installmentLine (agreement && tax.isSome) (tax.getD 0) ++
     quarterDate (agreement && (tax.getD 0) > 0) (rightsPayDate x) ++
     missingEstimate (agreement && tax.isNone) "Verify implementation by the earlier date.",
   taxLine c "Exclude commercial rights other than those subordinate to and directly supporting a farm.",
   taxLine (madeLandElection x) "Election is irrevocable.",baseLine c p.currentRetainedDevelopment,
   taxLine c "Apply the special definitions.",taxLine c "Land subject to qualifying easement.",
   taxLine p.domestic "US or US possession.",taxLine p.decedentOr2032AFamilyThroughoutThreeYears "Full three-year ownership.",
   quarterDate c p.contributed,taxLine c "Qualified perpetual restriction with commercial recreation limit.",
   taxLine (g != .other) "Authorized grantor.",
   taxLine (g == .decedent) "Decedent.",taxLine (g == .family2032Ae2) "Family member.",
   taxLine (g == .executor) "Executor.",taxLine (g == .trusteeIncludedInEstate) "Trustee.",
   taxLine true "Use the §2032A(e)(2) family class.",
   baseLine (c && p.contributed.stamp > x.death.stamp) (eligibleCharityLand x p),
   numbers (c && p.entityAttributionBP.isSome) (p.entityAttributionBP.getD 0),
   taxLine true "Executor may seek valuation statement under §7517."]

def timberGrant (value : Nat) : ConservedLand :=
  ⟨true,true,some 3000,.decedent,⟨2022,10,2⟩,true,true,1040000,40000,value,0,
   1000000,40000,0,false,⟨100000,0,0,60000⟩⟩
def landSample (value : Nat) : LandElection :=
  ⟨⟨2025,3,15⟩,⟨2025,12,15⟩,some ⟨2025,11,1⟩,14000000,false,true,[],timberGrant value,
   some ⟨2025,10,10⟩,none,some ⟨2026,8,15⟩,⟨2026,8,16⟩,1900000⟩
theorem dates_and_fractions :
    let x := landSample 299999
    let e := estateEasement x x.parcel
    percentLand e = 38 ∧ printedUPercentage e = 40 ∧ landDiscount e = 304000 ∧
    maximumU (parcelsForU {x with otherParcels := [timberGrant 300000]}) = 500000 ∧
    extraRightsTax x = some 1900000 ∧ rightsPayDate x = ⟨2027,2,28⟩ ∧
    extraRightsTax {x with implemented := x.soldOn} = some 0 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
