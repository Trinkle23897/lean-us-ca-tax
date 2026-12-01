import TaxLaw.ReviewEvidence
import TaxLaw.FoundationExit

namespace TaxLaw.FoundationEvidence
open Lean CodeConstructionLaw ReviewEvidence
open California (Date)

/-- Reg. §1.504-2. Amounts include covered uses and indirect transfers.
    Each aggregate and the respective net FMV are tested as of the first
    transfer counted for that comparison. -/
structure Transfer where
  c3TransferorOutside501h5LostStatusUnderRegulation : Bool
  after24MonthCutoffAndBeforeRestoration : Bool
  adequateFullConsideration : Bool
  exemptRecipient : Bool
  recipientC3 : Bool
  recipientC3AlsoH4 : Bool
  transferorContributesToRecipient401a : Bool
  commonControlAtTransferOrInNextTenTaxYears : Bool
  aggregateFromTransferor : Nat
  aggregateToThisTransferee : Nat
  transferorNetFMV : Nat
  transfereeNetFMV : Nat
  commissionerFoundAvoidance : Option Bool
  deriving Repr, ToJson, FromJson

def exceeds (x : Transfer) :=
  10*x.aggregateFromTransferor > 3*x.transferorNetFMV ||
    2*x.aggregateToThisTransferee > x.transfereeNetFMV

def transferee (x : Transfer) : List (Norm Effect) :=
  let consistent := x.aggregateToThisTransferee ≤ x.aggregateFromTransferor &&
    (!x.recipientC3AlsoH4 || x.recipientC3)
  let covered := consistent && x.c3TransferorOutside501h5LostStatusUnderRegulation &&
    x.after24MonthCutoffAndBeforeRestoration && !x.adequateFullConsideration &&
    x.exemptRecipient && !x.transferorContributesToRecipient401a &&
    (!x.recipientC3 || x.recipientC3AlsoH4)
  let controlled := x.commonControlAtTransferOrInNextTenTaxYears
  let large := exceeds x
  let smaller := 10*x.aggregateFromTransferor < 3*x.transferorNetFMV &&
    2*x.aggregateToThisTransferee < x.transfereeNetFMV
  let automatic := covered && controlled && large && !x.recipientC3
  let smallOnly := covered && controlled && smaller && !x.recipientC3
  let other := covered && large && ((!controlled && !x.recipientC3) ||
    (controlled && x.recipientC3AlsoH4))
  [clause True False (.duty "Treasury prescribes §504(a) anti-avoidance rules including common-control transfers."),
   clause (!consistent) False (.conflict "Check recipient status and the two aggregates."),
   clause automatic (x.commissionerFoundAvoidance == some false)
     (.barred "§501(a) exemption from the date paragraph (b) requirements are met."),
   clause (smallOnly || other) (x.commissionerFoundAvoidance != some true)
     (.barred (if smallOnly then "Exemption from the last transfer before proposed denial notice."
               else "Exemption from the date the substantive transfer requirements are met.")),
   clause ((smallOnly || other) && x.commissionerFoundAvoidance.isNone) False
     (.missing "Affirmative Commissioner determination of avoidance under §1.504-2(c)."),
   clause (covered && !automatic && !smallOnly && !other) False
     (.missing "Determine paragraph (c) coverage for equality or overlapping departures from paragraph (b).")]

def related : Transfer := ⟨true,true,false,true,false,false,false,true,310,100,1000,500,none⟩

theorem avoidance_and_exception :
    exceeds related ∧ !exceeds {related with aggregateFromTransferor := 300} ∧
    ((transferee {related with commissionerFoundAvoidance := some false}).map judge)[2]? = some .excepted ∧
    ((transferee {related with adequateFullConsideration := true}).map judge)[2]? = some .unmet :=
  by decide +kernel

/-- Five consecutive full taxable years starting with the notified period.
    A positive entry establishes §509(a)(1), (2) or (3) for the whole year. -/
structure Attempt where
  effective60MonthNotice : Bool
  firstTaxYear : Nat
  qualifiesByYear : List Bool
  deriving Repr, ToJson, FromJson

def failedAttempt (x : Attempt) : List (Norm Effect) :=
  let complete := x.qualifiesByYear.length == 5
  let failed := x.effective60MonthNotice && complete && !x.qualifiesByYear.all id
  [clause (x.effective60MonthNotice && !complete) False
     (.missing "Five annual findings for the notified 60-month period.")] ++
    x.qualifiesByYear.zipIdx.map fun (qualifies,i) =>
      clause failed (!qualifies) (.units "year exempt from Part II and Chapter 42" (x.firstTaxYear+i))

def fiveYears : Attempt := ⟨true,2021,[true,true,false,true,true]⟩

theorem partial_failure :
    ((failedAttempt fiveYears).map judge)[3]? = some .excepted ∧
    ((failedAttempt fiveYears).map judge)[4]? =
      some (.enacted (.units "year exempt from Part II and Chapter 42" 2024)) ∧
    ((failedAttempt {fiveYears with effective60MonthNotice := false}).map judge)[4]? = some .unmet :=
  by decide +kernel

structure Valuation where
  day : Date
  grossAssetFMVCents : Nat
  fixedLiabilitiesCents : Nat
  allowedEstimatedOrContingentCents : Nat
  overestimateRestoredCents : Nat
  deriving Repr, ToJson, FromJson

def netValue (v : Valuation) :=
  v.grossAssetFMVCents - (v.fixedLiabilitiesCents +
    (v.allowedEstimatedOrContingentCents - v.overestimateRestoredCents))

inductive FirstAction where
  | voluntaryNotice (day : Date)
  | willfulFlagrantOrFirstWillfulRepeatedAct (day : Date)
  deriving Repr, ToJson, FromJson

def FirstAction.day : FirstAction → Date
  | .voluntaryNotice d | .willfulFlagrantOrFirstWillfulRepeatedAct d => d

structure Exit where
  terminationUnder507a : Bool
  firstAction : FirstAction
  ceasedPrivateFoundation : Date
  atFirst : Valuation
  atExit : Valuation
  valuesAndBenefitsSubstantiated : Bool
  contributionTaxIncreasesCents : Nat
  foundationTaxIncreasesCents : Nat
  succeededBenefitsCents : Nat
  prescribedInterestToExitCents : Nat
  assetsTransferred : Bool
  deriving Repr, ToJson, FromJson

def benefit (x : Exit) :=
  x.contributionTaxIncreasesCents + x.foundationTaxIncreasesCents +
    x.succeededBenefitsCents + x.prescribedInterestToExitCents

def assetCeiling (x : Exit) := max (netValue x.atFirst) (netValue x.atExit)
def levy507 (x : Exit) := min (benefit x) (assetCeiling x)

def valuation (x : Exit) : List (Norm Effect) :=
  let active := x.terminationUnder507a
  let first := x.firstAction.day
  let last := x.ceasedPrivateFoundation
  let valid := first.valid && last.valid && first.stamp ≤ last.stamp &&
    x.atFirst.day == first && x.atExit.day == last &&
    [x.atFirst,x.atExit].all (fun y => y.overestimateRestoredCents ≤ y.allowedEstimatedOrContingentCents)
  let ready := active && valid && x.valuesAndBenefitsSubstantiated
  [clause active False (.duty "Recompute all covered income, estate and gift tax benefits, transferred benefits and interest under §1.507-5."),
   clause (active && !valid) False (.conflict "Check both valuation dates and restored contingent amounts."),
   clause (active && valid && !x.valuesAndBenefitsSubstantiated) False
     (.missing "Corroborate increases, market values and allowable liabilities."),
   clause ready False (.units "higher net asset value in cents" (assetCeiling x)),
   clause ready False (.cents (levy507 x)),
   clause (active && valid && x.assetsTransferred) False (.date first)]

def voluntary : Exit :=
  let a := Date.mk 2025 1 3
  let b := Date.mk 2025 5 1
  ⟨true,.voluntaryNotice a,b,⟨a,118000,10000,9000,1000⟩,⟨b,0,0,0,0⟩,true,80000,35000,25000,10000,true⟩

theorem valuation_caps_both (x : Exit) :
    levy507 x ≤ benefit x ∧ levy507 x ≤ assetCeiling x :=
  ⟨Nat.min_le_left ..,Nat.min_le_right ..⟩

theorem first_day_and_cap :
    levy507 voluntary = 100000 ∧
    ((valuation voluntary).map judge)[5]? = some (.enacted (.date ⟨2025,1,3⟩)) ∧
    ((valuation {voluntary with terminationUnder507a := false}).map judge)[4]? = some .unmet :=
  by decide +kernel

end TaxLaw.FoundationEvidence
