import TaxLaw.HouseholdClaims
import TaxLaw.TrustReceipt
import TaxLaw.AnnuityBasis
import TaxLaw.SpouseMaintenance

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

def includedTrust (q : Listed.ING) :=
  if Listed.ingCovered q then some (Listed.deemedOwner q).includedByGrantor else none

def incompleteGiftRows (q : Listed.ING) : List EstimateLine :=
  let a := Listed.ingCovered q
  let e := a && Listed.ingRelief q
  let charitable := 10*q.eligibleTo501c3 ≥ 9*q.distributableNetIncome
  [[clause a e (.dollars q.incomeIfEntirelyGrantor)],
    taxLine a "Apply 17745 to distributions even when income is attributed",
    baseLine e 0, taxLine (a && q.timelyIrrevocableResidentElection541) "Resident election on timely original return",
    taxLine (a && q.nongrantorState) "Nongrantor under California chapter 9",
    baseLine (a && charitable) q.eligibleTo501c3, taxLine (q.year ≥ 2023) "Definitions",
    taxUnless (q.nongrantorFederal && q.incomplete2511) q.charitableRemainder664 "Incomplete gift nongrantor trust",
    taxLine q.nongrantorFederal "Federal nongrantor",taxLine q.incomplete2511 "Federal incomplete gift",
    taxLine q.charitableRemainder664 "Exclude charitable remainder portion",
    taxLine a "Grantor is qualified taxpayer",taxLine e "Tax whole trust as resident under 17742",
    taxLine (q.year ≥ 2023) "FTB may regulate",
    taxLine (q.year ≥ 2023) "Other FTB guidance authorized outside ordinary rulemaking chapter"]

theorem trust_election_threshold :
    includedTrust (Listed.beneficiary 89999).portion = some 100000 ∧
    includedTrust (Listed.beneficiary 90000).portion = some 0 ∧
    includedTrust {(Listed.beneficiary 90000).portion with charitableRemainder664 := true} = none :=
  by decide +kernel

def receiptRoutes (m : Bool) (x : Listed.EntityRule) : List EstimateLine :=
  let rule := fun k => taxLine (x == k)
  if m then
    [rule .m "Apply subchapter M subject to express overrides",
     rule .exempt852b5 "Use section 17145",rule .gain852b3D "Do not apply section 852(b)(3)(D)",
     rule .report852g1A "Substitute 17145(a) in section 852(g)(1)(A)"]
  else [rule .s "Apply subchapter S subject to express overrides",
        rule .after1371f "Disregard post-termination cash distribution provision 1371(f)"]

def stateMaintenance (q : ReceiptsLaw.Agreement) : List EstimateLine :=
  let n := ReceiptsLaw.regularPayment false true q
  let continuing := Alimony.old q.instrument true q.paid.day
  [baseLine (n.isSome && continuing) (n.getD 0) ++
     missingEstimate n.isNone "Verify dates, eligible instrument and trust-income consequences",
   baseLine (n.isSome && !continuing) 0]

structure EarlyAccount where
  start : ReceiptsLaw.AnnuityElection
  receipt : California.Date
  taxableFederal : Nat
  unusedAdditionalCABasis : Nat
  affectedBy72MQTV : Nat
  modifiedSimpleRate : Bool
  notice18670Or18670_5OnQualifiedPlan : Bool
  employerPremium : ReceiptsLaw.EarlierPremium
  deriving Repr, ToJson, FromJson

def noticeDistribution (x : EarlyAccount) :=
  x.notice18670Or18670_5OnQualifiedPlan && x.receipt.valid && x.receipt.year ≥ 2000

def accountPenaltyCents (x : EarlyAccount) :=
  if noticeDistribution x then 0
  else if x.modifiedSimpleRate then 6*x.affectedBy72MQTV
  else (5*x.affectedBy72MQTV+1)/2

def annuityReceiptLines (notice : Bool) (x : EarlyAccount) : List EstimateLine :=
  let due := accountPenaltyCents x
  let period := ReceiptsLaw.amendments72 x.start
  let repeal := period.any fun q => q.2.1
  let valid := x.receipt.valid
  let simple := x.modifiedSimpleRate
  let provided := x.affectedBy72MQTV > 0
  let basis := ReceiptsLaw.basisAfter (x.taxableFederal,x.unusedAdditionalCABasis)
  if notice then [installmentLine (noticeDistribution x) due,
    taxLine (valid && x.receipt.year ≥ 2000) "Operative distribution period"] else
  [taxLine valid "Modify IRC 72",
   taxLine (period.any (·.1)) "Follow PL 99-514 with separate employee transition",
   taxLine (repeal && x.start.starting.year ≥ 1987) "Employee annuity repeal",
   taxLine (repeal && x.start.starting.year == 1986) "Elected employee annuity repeal",
   baseLine valid basis.1, baseLine valid x.taxableFederal,
   baseLine valid x.unusedAdditionalCABasis ++ baseLine valid basis.2,
   [clause (valid && provided) (simple || noticeDistribution x) (.cents due)],
   [clause (valid && provided && simple) (noticeDistribution x) (.cents due)],
   taxLine valid "Apply 72(f)(2) without following exceptions" ++
     taxLine (valid && ReceiptsLaw.employerCost true x.employerPremium) "Include employer-paid cost",
   taxLine valid "Disregard 2006 PPA section 844 change to 72(e)"]

def noticeAccount (hasNotice : Bool) : EarlyAccount :=
  ⟨ReceiptsLaw.summer 2,⟨2025,2,4⟩,12000,4000,8000,true,hasNotice,ReceiptsLaw.mission⟩

theorem basis_and_notice :
    ReceiptsLaw.basisAfter (12000,4000) = (8000,0) ∧
    accountPenaltyCents (noticeAccount false) = 48000 ∧
    accountPenaltyCents (noticeAccount true) = 0 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
