import TaxLaw.ExemptionComponents
import TaxLaw.CountyLiens

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open California (Date)
open CountyDeferral

/-- Record only income for the prior calendar year and the period
of membership. Use one record per member, cash amounts only except
where the section expressly requires more. -/
structure OccupantReceipts where
  agi : Int
  lossesDepreciationAndOtherNoncashAddBack : Nat := 0
  retirement : Nat := 0
  lottery : Nat := 0
  exemptInterest : Nat := 0
  giftsIncludingProperty : Nat := 0
  withinHousehold : Nat := 0
  lifeProceeds : Nat := 0
  allowedUnreimbursedLastIllness : Nat := 0
  spouseFuneral : Nat := 0
  pensions : Nat := 0
  homeGain : Nat := 0
  servicePay : Nat := 0
  scholarship : Nat := 0
  assistance : Nat := 0
  rail : Nat := 0
  sick : Nat := 0
  socialExMedicare : Nat := 0
  temporaryWC : Nat := 0
  unemployment : Nat := 0
  veterans : Nat := 0
  amtRequired : Bool := false
  amti : Int := 0
  normalTaxable : Int := 0
  deriving Repr, ToJson, FromJson

namespace OccupantReceipts
def collation (p : OccupantReceipts) : Household :=
  ⟨p.agi+p.lossesDepreciationAndOtherNoncashAddBack,p.retirement,p.lottery,p.exemptInterest,
    p.giftsIncludingProperty-p.withinHousehold,p.lifeProceeds,
    p.allowedUnreimbursedLastIllness+min p.spouseFuneral 5000,p.pensions,p.homeGain,
    p.servicePay+p.scholarship,p.assistance+p.rail,p.sick+p.temporaryWC+p.unemployment,
    p.socialExMedicare+p.veterans,if p.amtRequired then (p.amti-p.normalTaxable).toNat else 0⟩
def net (p : OccupantReceipts) := householdIncome p.collation
end OccupantReceipts

open OccupantReceipts in
theorem funeral_limit (p : OccupantReceipts) (h : p.spouseFuneral≥5000) :
    p.net=({p with spouseFuneral:=5000} : OccupantReceipts).net := by
  simp [net,collation,Nat.min_eq_right h]

inductive CountyTitle where
  | sole | buyerInPossession | life | commonOwnership | trust | mobileRegistered | otherPossessory
  deriving Repr, DecidableEq, ToJson, FromJson
inductive CountyUnit where
  | dwelling | realCondominium | buildingAndLandShare | permanentTaxableMobile | floating | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive CountyOccupants where
  | sole | spouse | directFamily | marriedToDirectFamily | otherEligibleCalifornian | ineligible
  deriving Repr, DecidableEq, ToJson, FromJson

/-- request.previousYear and request.ownerAndDwellingQualify are
derived from the member and title fields below. -/
structure SeniorCountyClaim where
  filing : CountyDeferral.Request
  members : List OccupantReceipts
  title : CountyTitle
  unit : CountyUnit
  heldWith : CountyOccupants
  principalHomeAndLand : Bool
  dulyRecordedHere : Option Date
  securedBill : Bool
  writtenConsent : Bool := false
  perjuryDeclaration : Bool := true
  interestPrinted : Bool := true
  cancelledCharges : Nat := 0
  otherBalanceAndInterest : Nat := 0
  wholeParcel : Bool := true
  deriving Repr, ToJson, FromJson

namespace SeniorCountyClaim
def income (x : SeniorCountyClaim) := (x.members.map OccupantReceipts.net).sum
def recorded (x : SeniorCountyClaim) :=
  x.dulyRecordedHere.any (fun d=>d.valid && d.stamp≤x.filing.appliedThisYear.stamp)
def consent (x : SeniorCountyClaim) :=
  x.writtenConsent || (x.title != .life && x.title != .buyerInPossession)
def owner (x : SeniorCountyClaim) :=
  x.recorded && x.title != .otherPossessory && (x.title != .mobileRegistered || x.unit== .permanentTaxableMobile)
def equity (x : SeniorCountyClaim) := sufficientEquity x.filing.market x.filing.liensAndOtherObligations
def residence (x : SeniorCountyClaim) :=
  x.owner && x.principalHomeAndLand && x.heldWith != .ineligible && x.equity && x.consent &&
    x.securedBill && x.unit != .floating && x.unit != .other
def input (x : SeniorCountyClaim) : CountyDeferral.Request :=
  { x.filing with
    previousYear:=⟨x.income,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
    allInformationAndForms:=x.filing.allInformationAndForms && x.perjuryDeclaration && !x.members.isEmpty
    ownerAndDwellingQualify:=x.residence }
def result (x : SeniorCountyClaim) := CountyDeferral.request x.input
def eligibility (x : SeniorCountyClaim) : List EstimateLine :=
  let s := x.input
  let t := metTest
  [t x.result.eligible,t (x.income≤35500),t (s.fullRetirementAgeAtDeadline || s.blindOrDisabled12050 || s.retroDueBy20110220AgeAtLeast62),
   t x.equity ++ taxLine (!x.equity) "Check right to submit a licensed appraisal after alternate valuation.",
   t s.onlyClaimant,t x.result.timely,t s.allInformationAndForms,
   baseLine x.result.voidIfClaimed (s.eligibleTaxes+x.cancelledCharges) ++
     taxLine x.result.voidIfClaimed "Void application and cancel roll credit."]
def receipts (x : SeniorCountyClaim) : List EstimateLine :=
  let d := fun (f : OccupantReceipts → Nat)=>baseLine true (x.members.map f).sum
  [signedLine true x.income,signedLine true (x.members.map (·.collation.agiDisallowingNetLossesDepreciationNoncash)).sum,
   d (·.retirement),d (fun p=>p.lottery-600),d (·.exemptInterest),d (fun p=>p.collation.outsideGiftsInheritancesIncludingKind-300),
   d (fun p=>p.lifeProceeds-p.collation.lastIllnessAndFuneral),d (·.pensions),d (·.homeGain),d (·.servicePay),d (·.scholarship),
   d (·.assistance),d (·.rail),d (·.sick),d (·.socialExMedicare),d (·.temporaryWC),d (·.unemployment),
   d (·.veterans),d (·.collation.excessAMTIIfRequired),d (·.lossesDepreciationAndOtherNoncashAddBack),
   numbers true (x.filing.yearStart-1)]
def ownership (x : SeniorCountyClaim) : List EstimateLine :=
  let t := fun k=>metTest (x.owner && x.title==k)
  [metTest x.owner,t .buyerInPossession,t .life,t .commonOwnership,t .trust,t .mobileRegistered,metTest x.recorded]
def home (x : SeniorCountyClaim) : List EstimateLine :=
  let h := fun k=>metTest (x.heldWith==k)
  let k := fun u=>metTest (x.unit==u)
  [metTest x.residence,h .sole,h .spouse,h .directFamily,h .marriedToDirectFamily,h .otherEligibleCalifornian,
   metTest x.principalHomeAndLand,k .realCondominium,k .buildingAndLandShare,k .permanentTaxableMobile,
   metTest (!x.residence),metTest (!x.equity),metTest (!x.consent),metTest (!x.securedBill),
   metTest (x.title== .otherPossessory),k .floating]
def process (x : SeniorCountyClaim) : List EstimateLine :=
  let r := x.result
  let s := securedEffect x.input x.otherBalanceAndInterest
  let done := s.indexEachOwnerAndCounty
  let m := baseLine done s.subventionAndApportionment
  [metTest x.input.allInformationAndForms,metTest r.eligible,metTest r.mayGrant,baseLine true r.deferredDollars,
   m,m,numbers done x.input.yearStart,taxLine done "Bar penalties and collection on deferred taxes.",
   baseLine done s.judgmentLienEntireParcel,taxLine (done && !x.wholeParcel) "Lien attaches to the larger parcel.",
   taxLine done "Record notice.",taxLine done "Name each owner.",taxLine done "Describe property.",
   taxLine done "Index owners and county."]
def window (x : SeniorCountyClaim) : List EstimateLine :=
  let f := x.filing
  [metTest x.result.timely,metTest f.allInformationAndForms,metTest x.perjuryDeclaration,metTest x.interestPrinted,
   quarterDate (f.extension.isSome && x.result.timely) (f.extension.getD f.appliedThisYear)]
end SeniorCountyClaim

def proceedsForCounty (n : Nat) : SeniorCountyClaim :=
  { filing:=CountyDeferral.sample 0 true,members:=[{agi:=30000,lifeProceeds:=n,spouseFuneral:=8000}],
    title:= .life,unit:= .dwelling,heldWith:= .sole,principalHomeAndLand:=true,
    dulyRecordedHere:=some ⟨2025,9,30⟩,securedBill:=true,writtenConsent:=true }

theorem proceeds_at_county_ceiling :
    (proceedsForCounty 10500).result.deferredDollars=4000 ∧
    (proceedsForCounty 10501).result.deferredDollars=0 ∧
    ({proceedsForCounty 10000 with writtenConsent:=false} : SeniorCountyClaim).result.eligible=false :=
  by decide +kernel

end TaxLaw.IncomeDeductionsLaw
