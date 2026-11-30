import TaxLaw.LicensedPayrollAndPool
import TaxLaw.AccessExpenseBands
import TaxLaw.ProtectingNaturalHeritage
import TaxLaw.CompanyBusinessTests

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open StateCreditLaw

def stateCreditBasis (corporate : Bool) :=
  instructionIf true (if corporate then "Apply against §23036 tax." else "Apply against §17039 net tax.")

def awardUse (p : Option Posting) (duration : Option Nat) : Finding :=
  let carry := (p.map (·.carried)).getD 0
  optionalAmount (p.map (·.used)) ++ optionalAmount (p.map (·.carried)) ++
    countIf (carry > 0 && duration.isSome) (duration.getD 0) ++
    instructionIf (carry > 0 && duration.isNone) "Carry until exhausted."

def receiptOnDonation (q : Option RequiredReceipt) : Finding :=
  instructionIf (q.any (·.doneeMustIssue)) "Donee must issue certificate at delivery." ++
    instructionIf (q.any (·.taxpayerMustCopy)) "Supply FTB the requested copy." ++
    countIf q.isSome ((q.map (·.missing.length)).getD 0) ++
    reviewIf (q.any (!·.missing.isEmpty)) "Complete missing certificate items."

def sharedFreight (corporate : Bool) (s : Shipment) : List Finding :=
  let x := transport s
  let arm := [stateCreditBasis corporate ++ centsIf x.isSome ((x.map (·.beforeRoundingCents)).getD 0) ++
    optionalAmount (x.map (·.amount.earned)) ++ reviewIf x.isNone "Verify transporter's own cost."]
  let split := if corporate then [ratioIf (x.isSome && s.totalCost>0) s.ownPaidOrIncurred s.totalCost] else []
  arm ++ split ++
    [optionalAmount (x.map (·.amount.reductionOfDeductibleCosts)),
     receiptOnDonation (x.map (·.receipt)),awardUse (x.map (·.current)) none]

def jointCorrectionsPay (corporate : Bool) (s : Corrections) : List Finding :=
  let p := venture s
  [stateCreditBasis corporate ++ shareIf s.directorAgreement2717 p.tenthsOfDollar 10 ++ amountIf true p.creditOnReturn,
   instructionIf p.includeEmployerAndFederalIdInAnnualList "Corrections must provide the annual list including employer and federal ID."]

def accessBandRows (corporate : Bool) (p : ExpenseLaw.AccessYear × Nat) : List Finding :=
  let a := ExpenseLaw.accessCredit true p.1
  [stateCreditBasis corporate ++ amountIf (a.isSome && p.1.plan.filedHere && Incentives.small p.1.plan)
       (Incentives.total p.1.plan) ++
     reviewIf (p.1.taxYear ≥ 1996 && a.isNone) "Confirm aggregation, election and access costs.",
   optionalAmount a ++ instructionIf a.isSome "Half of the first $250.",
   awardUse (a.map fun n => post (Incentives.grant n none) p.2 0) none]

def habitatCreditRows (corporate : Bool) (p : ConstructionLaw.Habitat × Nat) : List Finding :=
  let g := p.1
  let r := ConstructionLaw.exclusive corporate g
  let use := r.map (fun a => post a p.2 0)
  let old := g.given.year < 2015
  [stateCreditBasis corporate ++ optionalAmount (r.map (·.earned)),
   instructionIf (g.property37002 && g.acceptedByWCBUnderDivision28) "Wildlife Conservation Board approval.",
   shareIf (r.isSome && g.donor != .own) (g.approvedFMV*g.interestOnGiftBP) 10000 ++
     reviewIf (corporate && g.donor == .interestInLlcTaxedAsPartnership) "Resolve entity treatment under §23630(c).",
   awardUse (use.filter (fun _ => old)) (some 8),awardUse (use.filter (fun _ => !old)) (some 15),
   instructionIf (r.any (·.noOtherLocalBenefit)) "No other state credit or deduction for the property interest."]

def reservedLand (llc : Bool) : ConstructionLaw.Habitat × Nat :=
  (⟨if llc then .interestInLlcTaxedAsPartnership else .partnership,.state,true,true,⟨2025,11,20⟩,200000,2400⟩,8500)

def campusFundRows (corporate : Bool) (p : Admission × SpecialFund) : List Finding :=
  let a := StateCreditLaw.admit false p.1
  let openYear := p.1.contribution.year ≥ 2017 && p.1.contribution.year ≤ 2027
  let d := distribute p.2
  let accounting := if corporate then [] else
    [amountIf true p.2.revenue ++ reviewIf d.isNone "Check coverage of the General Fund and priority appropriations.",
     optionalAmount (d.map (·.revenuesArticleXVI)),optionalAmount (d.map (·.administration)),
     optionalAmount (d.map (·.outreach)),optionalAmount (d.map (·.continuousStudentAid))]
  [stateCreditBasis corporate ++ optionalAmount (a.map (·.award.earned)),
   amountIf openYear 500000000 ++ optionalAmount (a.map (·.sharedBalance)),
   instructionIf openYear "CEFA administers.",
   instructionIf openYear "Allocate and certify in order of receipt.",
   countIf openYear 45 ++ instructionIf openYear "Certificate of contribution and allowed amount.",
   countIf a.isSome ((a.map (·.agencyCopyDue)).getD 0),
   instructionIf openYear "CEFA must adopt necessary implementing regulations.",
   instructionIf openYear "APA exemption.",
   awardUse (a.map (·.current)) (some 6),optionalAmount (a.map (·.award.reductionOfDeductibleCosts))] ++
   accounting ++ [instructionIf true "College Access Tax Credit, including §12207.",dateIf true ⟨2028,12,1⟩]

def campusAward : Admission × SpecialFund :=
  (allocatedExample 20000,⟨145000,50000,22500,3000,1500⟩)

theorem campus_reduces_whole_deduction :
    (StateCreditLaw.admit false campusAward.1).map (fun r => (r.award.earned,r.award.reductionOfDeductibleCosts,r.current.carried)) =
      some (20000,40000,10000) ∧
    (distribute campusAward.2).map (·.continuousStudentAid) = some 68000 := by decide +kernel

theorem different_pass_through_lists :
    (ConstructionLaw.exclusive false (reservedLand true).1).map (·.earned) = some 26400 ∧
    ConstructionLaw.exclusive true (reservedLand true).1 = none := by decide +kernel
end TaxLaw.CorporateEarningsLaw
