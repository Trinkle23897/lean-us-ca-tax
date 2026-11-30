import TaxLaw.PreissueConsent
import TaxLaw.SafetyAnnuity
import TaxLaw.FederalRateYears

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open ProtectedLaw Proceeds

structure PolicyWriting where
  insured : Death
  buyer : Acquirer
  subject : PolicySubject
  director : Bool
  hceIgnoring414q1Bii : Bool
  familyOrBeneficiaryDistribution : Nat
  coveredEquityPurchase : Nat
  legacy : IssueHistory
  premium : PremiumData
  projections : Projection
  correction : PremiumCorrections
  deriving Repr, ToJson, FromJson

def issuedPolicy101 (x : PolicyWriting) : Death :=
  let h := x.legacy
  let legacy := h.issued.year<1985 && !h.insurerFixesBothAmountsAndTimes && !h.isExcludedAnnuityPortion
  let subject := involved x.subject
  {x.insured with
    transfer := acquired x.buyer
    verifiedContractAndCompleteHistory := x.insured.verifiedContractAndCompleteHistory && subject.isSome &&
      h.issued.valid && h.issued.stamp ≤ x.insured.owner.effectiveIssue.stamp && (!legacy || (flexRule h).isSome)
    earlyFlexible := legacy
    tests := h.moments
    termsLimitCash := h.termsEnforceNetSinglePremium
    statutoryFlexibleException := h.secretaryWaivedThisFailure && h.reasonableErrorEstablished && h.reasonableRemediationBeingTaken
    owner := {x.insured.owner with
      ownerBusinessOrRelatedIsBeneficiary := subject.getD false
      coveredUSEmployeeAtIssue := subject.getD false
      qualifyingPaymentsOrBuyout := x.familyOrBeneficiaryDistribution+x.coveredEquityPurchase
      directorOrQualifyingHCEWhenIssued := x.director || x.hceIgnoring414q1Bii}}

def obsoletePosition : EstimateLine := taxLine false "No operative text in this position."

def insuranceExclusion101 (x : PolicyWriting) (v : OngoingInsurance) : List EstimateLine :=
  let d := issuedPolicy101 x
  let z := proceeds .federal d
  let t := d.transfer
  let acquiredForValue := t.valuable && !t.reportablePolicySale
  let purchaseBarrier := taxLine t.reportablePolicySale "Reportable policy sale. Transfer exceptions disabled."
  let split := installment v
  let interestOnly := match v with | .interestOnly _ => true | _ => false
  let held := !interestOnly && split.isSome
  let exempt := baseLine held ((split.getD (0,0)).1)
  [baseLine (complete d) z.excluded ++ missingEstimate (!complete d) "Check dates, covered lives, proceeds and policy history.",
   baseLine z.transferRestriction t.pricePlusPayments,
   taxLine (acquiredForValue && t.carryoverBasis) "Basis exception.",
   taxLine (acquiredForValue && t.newOwner != .unrelated) "Permitted transferee.",
   baseLine t.valuable x.buyer.coveredInterestNotDeductible264a4,purchaseBarrier,purchaseBarrier,obsoletePosition,
   baseLine (complete d) z.interestIncome ++ baseLine interestOnly (split.getD (0,0)).2,
   exempt ++ baseLine held (split.getD (0,0)).2 ++ missingEstimate split.isNone "Value and regulatory proration required.",
   exempt, taxLine (!interestOnly) "Insurer retains proceeds under agreement.",
   exempt,quarterDate (held && d.died.valid) d.died,taxLine held "Discount using contract interest and prescribed mortality.",
   taxLine interestOnly "Use (c).",obsoletePosition]

def oldPremium101 (x : PolicyWriting) : List EstimateLine :=
  let h := x.legacy
  let p := x.premium
  let m := flexRule h
  let econ := economicTest p
  let r := econ.getD ⟨0,0,0,0,0,false⟩
  let ok := econ.isSome && p.issued.stamp == h.issued.stamp && (issuedPolicy101 x).earlyFlexible
  let a := fun k => baseLine ok k
  let age := p.attainedBeginningContractYear
  let bp : Nat → EstimateLine := fun n => [clause ok False (.rate n 10000)]
  let (years,b,endow,changed) := calculations x.projections
  let f := x.correction
  let net := remainingPremium f
  let refunded := ok && net.isSome && timely f
  let rider := fun t => baseLine (ok && p.rider==t) p.riderAmount
  let error := h.reasonableErrorEstablished && h.reasonableRemediationBeingTaken
  [taxLine (m==some true) "Pass flexible premium test." ++ taxLine (m==some false) "Fail." ++
      missingEstimate ((issuedPolicy101 x).earlyFlexible && m.isNone) "Complete dated tests required.",
   taxLine (m.isSome && h.moments.all validFlex) "Both tests hold throughout.",
   taxLine (m.isSome && h.moments.all (fun y => y.adjustedPremiums≤y.guidelineLimit)) "Premium limit respected.",
   taxLine (ok && r.passesCashCorridor) "Corridor met at this valuation.",
   taxLine (m.isSome && h.termsEnforceNetSinglePremium && h.moments.all (fun y => y.cashValue ≤ y.netSinglePremium)) "Net single premium alternative.",
   a r.guideline,a r.guideline,a p.singleAtIssueAdjustedForChanges,a p.levelToDateAdjustedForChanges,
   a p.singleAtIssueAdjustedForChanges,taxLine ok "Use guaranteed mortality and other charges.",
   bp r.singleRateBP,bp r.levelRateBP,numbers ok years,a b,numbers ok years,a endow,
   taxLine (ok && changed) "Adjust for benefit change.",
   a (withoutAddition p),taxLine (issuedPolicy101 x).earlyFlexible "Flexible premium contract issued before 1985.",
   baseLine (ok && net.isSome) (interim f),baseLine refunded f.refundPrincipal,baseLine refunded f.associatedInterest,
   bp (100*r.percentage),[clause (ok && age≤40) False (.rate 140 100)],
   [clause (ok && age>40) False (.rate r.percentage 100)],a p.grossCashValue,a (withoutAddition p),
   rider .guaranteedInsurability,rider .accident,rider .familyTerm,rider .premiumWaiver,
   baseLine (ok && net.isSome) (net.getD (0,0,none)).2.1,
   bp r.netSingleRateBP,taxLine ok "Use guaranteed mortality basis including additional benefits.",
   bp r.netSingleRateBP,bp (if p.issued.stamp < 19830701 then 300 else 400),bp p.guaranteedInterestBP,
   numbers (ok && x.projections.netSinglePremiumCalculation) years,
   taxLine (ok && error) "Secretary may waive.",taxLine (ok && h.reasonableErrorEstablished) "Reasonable error established.",
   taxLine (ok && h.reasonableRemediationBeingTaken) "Remedy underway.",
   taxLine (ok && error && h.secretaryWaivedThisFailure) "Failure waived.",
   taxLine (issuedPolicy101 x).earlyFlexible "Secretary prescribes implementing rules."]

def employeesAtIssue101 (x : PolicyWriting) : List EstimateLine :=
  let d := issuedPolicy101 x
  let e := d.owner
  let s := x.subject
  let er := applies .federal e
  let permit := er && signed e
  let event := fun k => taxLine (permit && k) "Full exception from employer ceiling."
  let relation := fun t => taxLine (s.employerAtIssue==t || s.directOrIndirectBeneficiary==t) "Applicable policyholder."
  [baseLine (er && complete d) (maximum .federal e d.lifeProceeds),
   taxLine permit "Test exceptions.",event (individualException e),
   event e.employeeWithinPrior12Months,event (x.director || x.hceIgnoring414q1Bii || e.highUnder105hUsing35Percent),
   event x.director,event x.hceIgnoring414q1Bii,event e.highUnder105hUsing35Percent,
   baseLine permit e.qualifyingPaymentsOrBuyout,baseLine permit x.familyOrBeneficiaryDistribution,
   baseLine permit x.coveredEquityPurchase,taxLine er "Employer-owned.",
   taxLine (s.ownerEngagedInBusiness && s.directOrIndirectBeneficiary != .unrelated) "Covered owner or beneficiary.",
   taxLine (s.employerAtIssue != .unrelated && e.coveredUSEmployeeAtIssue) "Employee when issued.",
   taxLine s.eligibleSingleLifeOrSeparatelyAccountedUnderMaster "Test separately accounted life.",
   taxLine er "Applicable policyholder.",relation .actualBusiness,relation .related267bOr707b1 ++ relation .commonControl52ab,
   relation .related267bOr707b1,relation .commonControl52ab,taxLine permit "Notice and consent satisfied.",
   taxLine e.writtenFaceNoticeBeforeIssue "Intent and maximum face amount.",taxLine e.priorConsentIncludingContinuedCoverage "Written continuing consent.",
   taxLine e.priorWrittenBeneficiaryNotice "Beneficiary disclosed.",numbers true s.coveredCitizensOrResidentsAndRoles.length,
   taxLine (s.coveredCitizensOrResidentsAndRoles.any (·.2 != .other)) "Employee includes officers, directors and HCEs.",
   numbers true (s.coveredCitizensOrResidentsAndRoles.filter (·.1)).length ++
     missingEstimate (s.coveredCitizensOrResidentsAndRoles.length != 1) "Determine both insureds for joint lives."]

def employer101 : PolicyWriting :=
  ⟨employer 2 true,{bought true with directlyOrIndirectlyAcquired:=false},
   ⟨true,.actualBusiness,.actualBusiness,[(true,.employee)],true⟩,
   false,false,0,0,{cannotMix with issued:=⟨2010,1,2⟩},
   ⟨⟨1983,2,8⟩,340,12000,22000,.familyTerm,2000,18000,17500,48⟩,
   ⟨30,75,10000,8000,20000,5000,false,false⟩,onReturn 60⟩

theorem consent_limits_cash101 :
    (proceeds .federal (issuedPolicy101 employer101)).excluded = 500000 ∧
    (proceeds .federal (issuedPolicy101 {employer101 with insured:=employer 2 false})).excluded = 80000 := by decide

end TaxLaw.IncomeDeductionsLaw
