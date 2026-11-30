import TaxLaw.CompensationAndEstate
import TaxLaw.ContingentPension
import TaxLaw.ClergyService
import TaxLaw.FederalRateYears

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
deriving instance Repr, ToJson, FromJson for Redress.Hotline, Fringe.IndianCountry

def awardParts (v : Redress.Compensation) :
    California.Date × Option Redress.Recovery × Option Redress.FundInterest :=
  match v with
  | .received r => (r.date,some r,none)
  | .interest f _ date => (date,none,some f)

def pastAwards (kind : Redress.Provision) (v : Redress.Compensation) : List EstimateLine :=
  let info := awardParts v
  let r := info.2.1
  let f := info.2.2
  let active := Redress.receivedOn info.1 kind
  let ok := Redress.eligible kind v
  let award := Redress.relief kind v
  let root := baseLine ok award.1
  let payment := ok && r.isSome
  let property := baseLine (ok && award.2.isSome) (award.2.getD 0)
  let reason := fun k => baseLine (payment && r.any (fun q => q.source == k)) award.1
  let fund := fun k => baseLine (ok && f == some k) award.1
  let eligibility := fun (test : Redress.Recovery → Bool) =>
    taxLine (active && r.any test) "Status under the statutory definition"
  let heading := taxLine active "Apply defined terms"
  if kind == .claims then
    [root,reason .germanUnresolvedClaims,property,reason .settledRecovery,heading,
     eligibility (fun q => q.persecution == .naziOrAxis && q.persecutionYear ≥ 1933 && q.persecutionYear ≤ 1945),
     eligibility (fun q => q.assetOwnedYear ≥ 1920 && q.assetOwnedYear ≤ 1945 && q.withheldSince1945 &&
       q.firstRecoveryYear ≥ 1995 && q.firstRecoveryYear ≤ q.date.year)]
  else
    let first := kind == .restitution
    [root,heading,property,eligibility (fun q => if first then
         ([.naziOrAxis,.naziControlledOrAllied].contains q.persecution && q.basisForPersecution != .other)
       else (q.persecution == .ottoman1915to1923 && [.race,.religion].contains q.basisForPersecution)),
     baseLine payment award.1,reason .dueToStatus,
     reason (if first then .wartimeLostAsset else .period1915to1923Compensation),
     taxLine payment "Include interest paid with the qualifying award",baseLine (ok && f.isSome) award.1] ++
    (if first then [fund .litigation964849,fund .internationalInsuranceAgreement,fund .USRestitution]
     else [fund .internationalSettlementOrganization,fund .USSettlement]) ++
    [taxLine active "Covered receipt date", taxLine (info.1.valid && !active) "No inference for earlier periods"]

def award1918 : Redress.Compensation :=
  .received ⟨.estate,.ottoman1915to1923,.religion,1918,.period1915to1923Compensation,0,false,0,500,54000,⟨2025,4,19⟩⟩
def recoveredArtwork (which : Redress.Source) : Redress.Compensation :=
  .received ⟨.heir,.naziOrAxis,.race,1935,which,1932,true,1995,1000,275000,⟨2025,8,12⟩⟩

theorem basis_tracks_recovery_authority :
    ProtectedLaw.oldAward .claims (recoveredArtwork .germanUnresolvedClaims) = some (276000,some 275000) ∧
    ProtectedLaw.oldAward .claims (recoveredArtwork .settledRecovery) = some (276000,none) ∧
    ProtectedLaw.oldAward .settlement award1918 = some (54500,some 54000) := by decide +kernel

def verdictRows (x : Redress.Confinement) : List EstimateLine :=
  let restored := Redress.restored x
  [baseLine (Redress.redress x) x.amount,taxLine restored "Wrongful incarceration",
   taxLine x.coveredConviction "Covered conviction",taxLine x.servedAnyOfSentence "Served part or all of sentence",
   taxLine x.innocencePardonAmnestyOrClemency "Innocence-based relief",
   taxLine x.reversedOrVacated "Judgment reversed or vacated",
   taxLine (x.reversedOrVacated && x.dismissedOrAcquittedAfterwards) "Subsequent dismissal or acquittal on retrial",
   taxLine x.coveredConviction "Federal or state offense including same course of conduct"]

def tipRows (x : Redress.Hotline) : List EstimateLine :=
  [[clause (x.authorized && x.directCrimeReportsEstablishedByGovernmentOr23701d)
     x.employedByFounderOperatorOrContributor (.dollars x.reward)],
   taxLine x.directCrimeReportsEstablishedByGovernmentOr23701d "Qualifying direct reporting channel",
   taxLine x.employedByFounderOperatorOrContributor "Employee excluded"]

def uniformRows (survivor : Bool) (x : Uniform.Claimed) : List EstimateLine :=
  let on := Uniform.active survivor x
  let eligible := on && !Uniform.over x
  let higher := x.filing == .mfj || x.filing == .qss
  [baseLine on (Uniform.excluded x),taxLine on "Apply eligibility and pay definitions",
   taxLine eligible "Qualified taxpayer",baseLine (eligible && higher) 250000,baseLine (eligible && !higher) 125000,
   taxLine (Uniform.eligible survivor x.source) (if survivor then "Designated survivor under DOD plan" else "Uniformed service retired pay"),
   quarterDate true ⟨2030,12,1⟩]

def survivorClaim (plus : Nat) : Uniform.Claimed :=
  ⟨2025,.hoh,125000+plus,.survivor true true,26000⟩

def retainerRows (r : Uniform.Retainer) : List EstimateLine :=
  let valid := (ProtectedLaw.retainer122 r).isSome
  let pay := baseLine valid
  let result := Uniform.reduced r
  [pay r.chapter73Reduction ++ missingEstimate (r.uniformMemberOrFormer && !valid)
    "Prior recovery exceeds contract consideration",pay result.2.used ++ pay result.2.balance,
   pay (r.pre1966Reductions+r.deposits1438Or1452d),pay r.pre1966Reductions,pay r.deposits1438Or1452d]

theorem retirement_has_two_caps :
    Uniform.excluded (survivorClaim 0) = 20000 ∧ Uniform.excluded (survivorClaim 1) = 0 ∧
    (Uniform.reduced ⟨true,950,650,4000,2000,5500⟩).1 = 1450 := by decide +kernel

def countryRows (r : Fringe.IndianCountry) : List EstimateLine :=
  let years : Bool := r.year ≥ 2018
  let ok := years && r.memberOfFederallyRecognizedTribeInCA && r.residesInCaliforniaIndianCountry
  let wages := r.otherwiseIncludible32EarnedFromCaliforniaIndianCountry
  [baseLine ok wages,taxLine years "Tribal residence and source required",
   baseLine years wages,taxLine ok "Qualifying resident and member",
   taxLine years "Use section 30101.7 definition"]

def parsonageRows (r : Fringe.Minister) : List EstimateLine :=
  let award := baseLine r.ministerialServiceCompensation
  [award (Fringe.housing false r),award r.valueOfResidenceFurnished,
    award (Fringe.housing false r - r.valueOfResidenceFurnished)]

end TaxLaw.IncomeDeductionsLaw
