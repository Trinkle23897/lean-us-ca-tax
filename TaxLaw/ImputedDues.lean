import TaxLaw.AuditShares
namespace TaxLaw.Disputes
open SourceReading Procedure Merchants Lean
structure Partnership where
  roster : Roll
  closedAudit : Option Elections
  allocation : List Interest
  verifiedStateIndividualRateBP : Option Nat
  singlePositiveOrdinaryAdjustmentNoFederalModificationsAndStateRulesEstablished : Bool
  deriving Repr,ToJson,FromJson
structure Imputed where
  statementsCounted : Nat
  optedOutFor2025 : Bool
  completedPushOut : Option Compliance
  assessedOnFirmUSCentsHere : Option Nat
  partnerComputationRequiredUS : Bool
  caInLieuUnroundedUnits1e4Dollars : Option Nat
  caNonresidentGroupOrPartnerReportingInstead : Bool
  caSeparateUnitaryAmendments : Nat
  deriving Repr,ToJson,DecidableEq
def groupAmount (shares : List Interest) (rate : Option Nat) : Option Nat :=
  let c := (shares.map corporateTaxBase).sum*884
  let i := (shares.map personalTaxBase).sum
  if i==0 then some c else rate.map (fun r => c + r*i)
theorem rate_unresolved (xs : List Interest) (positive : (xs.map personalTaxBase).sum>0) :
    groupAmount xs none = none := by simp [groupAmount, Nat.ne_of_gt positive]
def auditOutcome (shares : List Interest) (rate : Option Nat) (n : Nat) (r : Compliance) : Imputed :=
  let iu := federalIU (shares.map Interest.ordinaryPositiveIncrease).sum
  ⟨n,false,some r,some (if r.pushesOut then 0 else iu),r.pushesOut,
    if r.pushesOut then none else groupAmount shares rate,r.pushesOut,
    (shares.filter (fun a => a.classOfPartner==.unitary && !a.previouslyReportedAndPaidInCA)).length⟩
theorem no_second_iu (shares : List Interest) (rate : Option Nat) (n : Nat) (r : Compliance)
    (shifted : r.pushesOut) : (auditOutcome shares rate n r).assessedOnFirmUSCentsHere = some 0 ∧
    (auditOutcome shares rate n r).caNonresidentGroupOrPartnerReportingInstead = true := by
  simp [auditOutcome,shifted]
def evaluateFirm (x : Partnership) : Except String Imputed := do
  let owner := x.roster
  let partners := owner.eligibleIndividualsCorporationsDeceasedEstates+
     owner.sCorporationShareholderStatementCounts.length+owner.otherIneligibleOwners
  if !x.singlePositiveOrdinaryAdjustmentNoFederalModificationsAndStateRulesEstablished ||
      partners<2 || owner.sCorporationShareholderStatementCounts.contains 0 ||
      x.allocation.length>partners || (optOut owner && x.closedAudit.isSome) ||
      (x.closedAudit.isSome != !x.allocation.isEmpty) ||
      x.allocation.any (fun a => a.ordinaryPositiveIncrease==0 || a.apportionedOrSourcedToCA>a.ordinaryPositiveIncrease) ||
      x.verifiedStateIndividualRateBP.any (fun k => k != 1230 && k != 1330) then
    throw "Check reviewed-year owners, compliance with election procedures, audited amounts, source, exclusions and rates."
  let n := statements owner
  if let some e := x.closedAudit then
    if e.finalNoticeIssued.year<2026 then throw "Only subsequent adjustments to 2025."
    return auditOutcome x.allocation x.verifiedStateIndividualRateBP n (← electionPeriods e)
  return ⟨n,optOut owner,none,none,false,none,false,0⟩
def smallSale (n : Nat) : Partnership := ⟨⟨98,[n],0,true,true,true⟩,none,[],none,true⟩
def pushTo (vote deliver : Nat) (prepaid personal : Bool) : Partnership :=
  let e : Elections := ⟨⟨2027,1,11⟩,⟨2027,4,15⟩,
      if vote==0 then none else some ⟨2027,2,vote⟩, if deliver==0 then none else some ⟨2027,6,deliver⟩,[],false⟩
  let r : Interest := ⟨if personal then .resident else .ordinaryCorporation,50000,30000,prepaid⟩
  ⟨⟨2,[],0,false,true,true⟩,some e,[r,⟨.ordinaryCorporation,50000,30000,false⟩],none,true⟩
end TaxLaw.Disputes
