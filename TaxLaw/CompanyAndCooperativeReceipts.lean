import TaxLaw.CompanyBusinessTests
import TaxLaw.FiscalTransition
import TaxLaw.MaritimeAccounts
import TaxLaw.FarmReceipts
import TaxLaw.RetailLease

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
def throughChangeOfLaw (x : SmallFirm.Years) : List Finding :=
  let v := SmallFirm.weighted true x
  let s := SmallFirm.spans true x
  let days := v.beforeDays+v.onOrAfterDays
  [amountIf s v.weightedTax,
   shareIf s (v.beforeDays*x.oldYearFull) days,
   shareIf s (v.onOrAfterDays*(if x.isRepeal then 0 else x.newYearFull)) days,
   amountIf s v.stateRefundOrCredit ++ amountIf (s && x.noticeAndDemand) v.stateDueOnDemand]
structure CompanyGross where
  other61AfterCaliforniaExceptions : Int
  part10PartnershipGross : List Int
  part10TrustOrEstate : List Int
  allocationsAndNoOverlap : Bool
  deriving Repr, ToJson, FromJson
def stateCorporateInclusions (x : CompanyGross) : List Finding :=
  let n := balanceIf x.allocationsAndNoOverlap
  let p := x.part10PartnershipGross.sum
  let t := x.part10TrustOrEstate.sum
  [n (x.other61AfterCaliforniaExceptions+p+t) ++ reviewIf (!x.allocationsAndNoOverlap) "Identify attributable Part 10 gross receipts.",
   n p,n t]
abbrev PledgedCCC := Listed.Method × Nat
def pledgeForCommodities (x : PledgedCCC) : List Finding :=
  [optionalAmount (ReceiptsLaw.loanChoice x),
   instructionIf (Listed.permissible x.1 && x.1.chosen) "Bind subsequent years until approved method change." ++
    reviewIf (!Listed.permissible x.1) "Obtain FTB consent for changing from receipt-year inclusion."]
def allocationInKind (x : Listed.Patronage) : List Finding :=
  let r := ReceiptsLaw.agricultural x
  let ok := r.isSome
  [optionalAmount (r.map (·.included)),amountIf (ok && x.method.chosen) x.receivedFaceThisYear,
   amountIf ok x.redemptionOfDeferred,optionalAmount (r.map (·.disclosure)),
   instructionIf ok "Both elections bind until FTB approval." ++ reviewIf (!ok) "Verify election continuity and noncash allocation.",
   optionalDate (r.bind (·.assessmentCannotCloseBefore)) ++
     reviewIf (r.any (·.checkUnnotifiedGain)) "Obtain FTB notification. Four-year minimum overrides an ordinary assessment bar."]
def retailTenantStateRows (x : Lender.Buildout) : List Finding :=
  let r := ProtectedLaw.cashOrReduction true x
  [optionalAmount (r.map (·.exempt)) ++ instructionIf r.isSome "Report construction allowance on both returns.",
   instructionIf (r.any (·.nonresidentialLessorProperty)) "Lessor property under §24349(e)(2).",
   countIf true x.stateTermMonths24349 ++ instructionIf r.isSome "At most 15 years under §24349(e)(3)."]
structure CaliforniaFleetFund where
  accounts : ReceiptsLaw.InYear
  priorDeposit : ReceiptsLaw.Deposit
  historical24402EntitlementEstablished : Bool
  deriving Repr, ToJson, FromJson
def caMerchantWithdrawal (co : Bool) (s : CaliforniaFleetFund) : Option Listed.Withdrawal := do
  let f := s.accounts.fund
  guard (f.highestApplicableRateBP == (if co then 884 else 1230))
  ReceiptsLaw.allowedDraw (some co) s.accounts
def maritimeReceipts (co : Bool) (x : CaliforniaFleetFund) : List Finding :=
  let v := caMerchantWithdrawal co x
  let d := x.priorDeposit
  let q := x.accounts.corporation == co && (d.qualifiedDividend == 0 || x.historical24402EntitlementEstablished)
  let s := v.isSome && !x.accounts.fund.validAgreementAndQualifiedVesselAcquisition
  let yes := instructionIf s
  [optionalAmount (v.map (·.reduceAssetBasis)) ++ reviewIf v.isNone "Verify withdrawal, balances, vessel and applicable highest rate.",
   centsIf q (ReceiptsLaw.capitalFor (ReceiptsLaw.jurisdiction true co) d),
   centsIf q (70*d.qualifiedDividend),
   amountIf q d.qualifiedDividend ++ reviewIf (!q) "Establish historical §24402 entitlement in light of Farmer Bros.",
   amountIf q d.exemptInterest,yes "Nonqualified withdrawal interest follows §7518(g)(3).",
   yes "Apply the §19101 interest provisions.",yes "Substitute the §19131 penalty provisions.",
   optionalAmount (v.map (·.specialTaxBeforeInterest)),
   yes "Exclude the withdrawal from ordinary gross income and increase the tax separately.",
   ratioIf s x.accounts.fund.highestApplicableRateBP 10000,yes "Disregard the federal capital-gain rate cap."]
def vesselExample (co : Bool) : CaliforniaFleetFund :=
  ⟨⟨⟨⟨8000,3000,4000⟩,6000,false,true,true,if co then 884 else 1230⟩,co⟩,⟨0,1200⟩,false⟩
theorem vessel_tax_and_retail_term :
    (caMerchantWithdrawal true (vesselExample true)).map (·.specialTaxBeforeInterest) = some 530 ∧
    (caMerchantWithdrawal false (vesselExample false)).map (·.specialTaxBeforeInterest) = some 738 ∧
    (ProtectedLaw.cashOrReduction true (ProtectedLaw.improving 1)).map (·.exempt) = some 85000 ∧
    ProtectedLaw.cashOrReduction false (ProtectedLaw.improving 1) = none :=
  by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
def assessedAcrossYears : SmallFirm.Years :=
  ⟨⟨2024,7,1⟩,⟨2025,6,30⟩,⟨2025,1,1⟩,false,false,true,false,10000,13650,10000,true⟩
theorem increase_due_after_notice :
    (SmallFirm.weighted true assessedAcrossYears).stateDueOnDemand = 1810 ∧
    (SmallFirm.weighted true {assessedAcrossYears with noticeAndDemand := false}).stateDueOnDemand = 0 ∧
    (ReceiptsLaw.agricultural (ReceiptsLaw.farmReturn false)).map (·.disclosure) = some 2200 ∧
    ReceiptsLaw.agricultural (ReceiptsLaw.farmReturn true) = none :=
  by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
