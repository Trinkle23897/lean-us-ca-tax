import TaxLaw.TargetedWorkerEligibility

namespace TaxLaw.BusinessCreditsLaw
open Lean StateCreditLaw CodeConstructionLaw

structure HireClaim where
  job : JobCredit
  employerElection : Option Election
  deriving Repr, ToJson, FromJson

def certifiedPay (q : HireClaim) :=
  let x := q.job
  let known := documentedGroup x &&
    q.employerElection.toList.all (fun a => (electionDeadline false a).any (·.2))
  let used := jobsWages x
  let first := !x.secondFamilyYear
  let blocked := x.wagesInWindow.filter (·.forStruckOrLockedOutService)
  let training := x.wagesInWindow.filter (·.federallyFundedTraining)
  let family := wageLimit x.target == 10000
  let qualified := known && admittedWork x && workRate x > 0 && wageLimit x.target > 0
  let head : CreditRows :=
    [[fractional known ((jobCredit x).getD 0) 100, rateWhen (qualified && first) (100*workRate x),
      requireReview (!known) "Check service-year pay windows, wage definition, prior use, certificates and election"],
     [note true "Classify wages for this employer and taxable year"],
     [money qualified ((x.wagesInWindow.map (paidInGroup x.target)).sum-x.reduction482e)],
     [money (qualified && first) used,
      note (first && targetLetter x.target != "F") "First service year starts the day work begins"],
     [money (qualified && first) (wageLimit x.target)],
     [note true "Apply the statutory exclusions by payroll period"],
     [note true "Use §3306(b) wages without the FUTA dollar limit, subject to §51(c) and (h)"],
     [money (!training.isEmpty) (training.map PayrollItem.paid).sum,
      note (!training.isEmpty) "Exclude pay for the period of federally funded on-the-job training"],
     [money true x.reduction482e, note true "Reduce qualified wages by all employer IV-A §482(e) payments for the individual"],
     [note (!blocked.isEmpty) "Apply the labor-dispute wage exclusion"],
     [note (!blocked.isEmpty) "Principal place of employment is the plant or facility"],
     [note (!blocked.isEmpty) "Strike or lockout affects employees there"],
     [money (!blocked.isEmpty) (blocked.map PayrollItem.paid).sum, note (!blocked.isEmpty) "Exclude affected or substantially similar services"],
     [money (decide (x.began.stamp > 20251231)) 0],
     [note true "Former §3111(d) hiring relief required opting out for overlapping first-year pay"]]
  let tailRows : CreditRows :=
    [[note family "Long-term family assistance has two qualifying service years"],
     [rateWhen (qualified && family && !first) 5000],
     [money family 10000, note family "Separate cap in each service year"],
     [money (qualified && family && !first) used],
     [note (family && !first) "Second-year wages of a certified long-term family assistance recipient"],
     [note (family && !first) "Second service year begins immediately after the first"],
     [note family "Special agriculture and railroad wage definitions apply under §51(h)"],
     [money family 10000],
     [fractional family 83333 100],
     [money (decide (2*x.paidInTrade ≤ x.totalPayThisYear)) 0,
      note true "More than half of annual remuneration must be for services in the employer's trade or business"],
     [note true "Test §51(f) and (h)(1) separately by employer before group consolidation"],
     [note true "US Employment Service and IRS keep employers apprised of the credit"],
     [note true "Special unemployment insurance wage rules"],
     [note true "If agricultural labor exceeds half any pay period, apply §3121(a) with $6,000 deemed annual base subject to §51(e)(3)"],
     [note true "If §3306(c)(9) remuneration exceeds half, use railroad contribution pay with a $500 monthly base subject to §51(e)(3)"],
     [note true "§51(h)(2) uses unemployment insurance wages disregarding dollar limitations"],
     [money x.relatedOwnerTrustOrDependent 0],
     [note true "§152(d)(2)(A)–(G) relatives of the taxpayer or >50% value owner or capital and profits owner under §267(c)"],
     [note true "Estate or trust grantor, beneficiary, fiduciary and their listed relatives"],
     [note true "§152(d)(2)(H) dependents of the taxpayer, covered corporate owner or estate or trust parties"],
     [money x.previouslyEmployed 0],
     [rateWhen (qualified && first && x.hoursWithGroup < 400) 2500],
     [money (decide (x.hoursWithGroup < 120)) 0],
     [money x.electedOut 0],
     [note true "Make or revoke before the third anniversary of the unextended return deadline"] ++
       q.employerElection.toList.map (fun e => countWhen ((electionDeadline false e).isSome)
           (((electionDeadline false e).map Prod.fst).getD 0)),
     [requireReview (q.employerElection.any (fun e => !e.prescribedForm)) "Use the prescribed election or revocation procedure"],
     [money true x.wagesUsedPreviously, note true "Successor uses predecessor's service start and reduces remaining room by prior use"],
     [note true "Customer receipts expected for the employee's services must strictly exceed remuneration for them",
      money true ((x.wagesInWindow.filter (fun w => w.expectedReceiptFromCustomer.any (· ≤ w.paid))).map PayrollItem.paid).sum]]
  head ++ qualifyingClasses x ++ hiringNotices x ++ tailRows

structure PayrollShare where
  group : EmployerGroup
  wagesOrIncome : GroupClaim
  deriving Repr, ToJson, FromJson

def corporatePayroll : EmployerGroup → Bool
  | .parentAndSubsidiaries _ | .brotherSister _ => true
  | _ => false

def controlledPayroll (x : PayrollShare) : CreditRows :=
  let s := x.wagesOrIncome
  let integrated := integratedPayroll x.group == some true
  let corporate := integrated && corporatePayroll x.group
  let ratio := workShare s
  let divided := fun b =>
    let a := ratio.getD (0,0,false)
    fractional (b && ratio.isSome) a.1 (a.2.1*100)
  let wages := s.basis == .integratedPayroll
  let exempt := s.basis == .exemptNo521
  let fiduciary := s.basis == .fiduciaryIncome
  let special := s.basis == .special46Rule
  [[divided (corporate && wages), note corporate "Controlled corporate group is one employer",
     requireReview (wages && (!integrated || ratio.isNone)) "Verify common employer and member share of credit-producing pay"],
   [note (corporatePayroll x.group) "Parent-subsidiary links require more than 50 percent of vote or value under §1563(a)(1)"],
   [note (corporatePayroll x.group) "Disregard §1563(a)(4) and (e)(3)(C)"],
   [note (!corporate && integrated) "Apply common-control regulations to incorporated and other trades"],
   [note (!corporate && integrated) "Treat commonly controlled trades as a single employer"],
   [divided (!corporate && integrated && wages)],
   [note integrated "Apply principles similar to §52(a)"],
   [money exempt 0, note exempt "Exempt employers outside §521 receive no §38 work opportunity credit"],
   [note (exempt && s.exemptVeteranPayrollTest) "Use §3111(e) for eligible veteran payroll credit"],
   [note fiduciary "Apportion the estate or trust credit"],
   [divided fiduciary, requireReview (fiduciary && ratio.isNone) "Check total and allocable fiduciary income"],
   [note fiduciary "Apply beneficiary's own §38(c) limit to the apportioned §38(a) credit"],
   [requireReview special "Apply special entity allocation regulations"],
   [note special "Includes regulated investment company or REIT taxed under subchapter M"],
   [note special "Includes §1381(a) cooperative"],
   [note special "Use rules similar to former §46(e) and (h) before the Revenue Reconciliation Act of 1990"]]

def sharedWagesSample : PayrollShare :=
  ⟨.parentAndSubsidiaries (twoCompanies 5001),⟨.integratedPayroll,240000,6000,1500,false⟩⟩

end TaxLaw.BusinessCreditsLaw
