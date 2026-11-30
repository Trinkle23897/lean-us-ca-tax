import TaxLaw.CertificationOfPensionRisk

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open EmployeePlan California

def unionAnnualSchedule : List Finding :=
  let rule := instructionIf true
  [rule "Update annually and file with annual report.",
   rule "Update rate schedules annually.",
   rule "Relied-upon schedule governs negotiated contract term.",
   rule "Initial bargaining default.",
   rule "Agreement in effect on entry expired.",
   rule "No conforming terms after schedules furnished.",
   rule "Implement default schedule.",
   rule "Default on later renewal.",
   rule "Conforming agreement expired.",
   rule "Negotiations using updated schedules unsuccessful.",
   rule "Reapply prior schedule as updated.",
   rule "Implement 180 days after expiration."]

def unionPendingAdoption : List Finding :=
  let rule := instructionIf true
  [rule "Between initial certification and adoption.",
   rule "Prohibit adverse agreement terms.",
   rule "Contribution reductions.",
   rule "Suspended contributions on service.",
   rule "New direct or indirect exclusion of younger or new workers.",
   rule "Bar amendments increasing benefit, accrual or vesting liability except legally required terms."]

def improvementBenchmarks (q : UnionRecovery) : List Finding :=
  let rule := instructionIf true
  let rate := lessRapidImprovement q
  let adopted := q.adoption
  let first := adopted.all (fun d => q.firstDay.stamp ≤ d.stamp)
  let qualified := q.initialSerious && q.initialFundedBP>7000
  let special := instructionIf qualified
  List.flatten [[rule "Require improvement actions when endangered.",
   dateIf first (Statute.plusDays 329 q.firstDay),
   optionalDate (adopted.map (Statute.plusDays 30)),
   rule "Furnish reasonable schedules to bargaining parties.",
   rule "One cuts future accruals before requiring increases.",
   rule "One increases contributions without reducing accruals.",
   rule "Other viable schedules permitted.",
   rule "Use statutory benchmarks.",
   rule "No new adoption during existing period.",
   rule "Define improvement program.",
   rule "Offer actions expected to achieve both tests.",
   ratioIf true (improvementRateBP q) 10000,
   ratioIf true q.initialFundedBP 10000,
   ratioIf (!rate) 33 100,
   rule "No closing-year deficiency including extensions.",
   ratioIf rate 20 100,
   rule "Determine improvement period.",
   optionalDate (nextUnionPeriod q) ++ countIf (!rate) 10,
   optionalDate (adopted.map (fun d => ISO.afterMonths d 24)),
   optionalDate q.expirationForThreeQuarters ++ rule "Compare expiration of agreements covering 75% at certification deadline.",
   countIf rate 15,
   rule "Both statuses clear, period ends prior year.",
   rule "Upon critical status end before first rehabilitation year.",
   rule "Still endangered after period, restart and maintain consistency until new plan.",
   special "Serious plan initially above 70%.",
   special "For relaxation certify inability to meet ordinary goals within 30 days.",
   special "Use concession only for years beginning by last relevant agreement expiry.",
   special "Continue for later year on annual certified inability."],
    unionAnnualSchedule,
    [rule "Adoption period from certification until improvement period.",
     rule "Prohibit inconsistent amendments from adoption.",
     rule "Increases require certified additional contributions and timely benchmarks."],
    unionPendingAdoption]

def rehabilitationMeasures (q : UnionRecovery) : List Finding :=
  let status := unionStatus2025 q
  let rule := instructionIf true
  let p := q.contribution
  let first := p.initialCriticalYear
  let beginning := q.adoption
  let charge := unionSurcharge q
  let valid := status.any rehab
  let exit := q.previouslyCritical && !valid
  let exceptional := instructionIf q.automaticAmortizationExtension
  let hold := instructionIf q.priorExitByAutomaticExtension
  List.flatten [[rule "Critical plan rehabilitation required.",
   dateIf first (Statute.plusDays 329 q.firstDay),
   optionalDate (beginning.map (Statute.plusDays 30)),
   rule "Supply viable contribution or benefit schedules to bargaining parties.",
   rule "Additional alternative schedules permitted.",
   rule "Default requires maximum lawful accrual and adjustable benefit cuts before contribution increases.",
   rule "Existing period does not restart every year.",
   rule "Define rehabilitation.",
   rule "Select viable actions.",
   rule "Project emergence by period end.",
   rule "After exhausting reasonable measures pursue later exit or forestall insolvency.",
   rule "Document annual standards, schedules, alternatives, difficulty and expected exit."],unionAnnualSchedule,
    [rule "Determine rehabilitation interval.",
   optionalDate (nextUnionPeriod q) ++ countIf true 10,
   optionalDate (beginning.map (fun d => ISO.afterMonths d 24)),
   optionalDate q.expirationForThreeQuarters ++ rule "Use agreements covering at least 75% at certification deadline.",
   instructionIf exit "End rehabilitation at preceding year close.",
   instructionIf (valid && q.previouslyCritical) "Continue until certified emergence.",
   rule "Ordinarily all objective critical tests must cease.",
   instructionIf q.noDeficiencyWithinTenOnExitTest "No deficiency through nine succeeding years excluding shortfall method, including permitted extensions.",
   instructionIf q.noInsolvencyWithinThirty "No projected insolvency in thirty succeeding years.",
   exceptional "Automatic extension emergence exception.",
   exceptional "Project no deficiency through nine following years taking automatic extension into account.",
   exceptional "Thirty succeeding years solvent.",
   exceptional "Other critical triggers cannot alone prevent emergence.",
   hold "Restricted reentry following automatic-extension exit.",
   hold "Deficiency within ten including extensions.",
   hold "Alternatively projected insolvency within thirty succeeding years.",
   rule "Adoption period from certification until rehabilitation period.",
   rule "Apply lesser floor for default accrual.",
   rule "Monthly normal single life benefit 1% of required contribution or equivalent standard.",
   rule "Lower initial plan rate.",
   rule "Sponsor selects representative units. Alternative schedules may vary.",
   centsIf charge.isSome (charge.getD 0) ++ reviewIf charge.isNone "Verify dates.",
   rule "Pay on contribution schedule. Enforce late payment under ERISA §515.",
   optionalDate p.consistentAgreementEffective ++ rule "Surcharge ceases at effective conforming agreement.",
   dateIf p.notice.valid (Statute.plusDays 30 p.notice),
   rule "Surcharge generates no benefit accrual.",
   rule "Adjust permitted benefits under negotiated terms subject to notice.",
   rule "Protect commencements preceding first critical notice except recent unguaranteed increases.",
   rule "Fund inactive participants and reduce where appropriate and lawful.",
   rule "Adjustable categories.",
   rule "Post-retirement death, 60-month guarantees and disability outside pay status.",
   rule "Early benefits, subsidies and options other than qualified joint survivor form.",
   rule "Increases ineligible for PBGC guarantee due to less than 60 months since later adoption or effect.",
   rule "Protect normal accrued benefit except recent unguaranteed increases.",
   rule "Give notice at least 30 days before general reduction.",
   rule "Participants and beneficiaries.",
   rule "Contributing employers.",
   rule "Representative unions.",
   rule "Mandatory notice contents.",
   rule "Explain effect intelligibly.",
   rule "Specify rights, remedies and Labor contact.",
   rule "Delivery requirements.",
   rule "Prescribed form and method.",
   rule "Understandable by average participant.",
   rule "Reasonably accessible paper, electronic or other means.",
   rule "Treasury model notice permitted."]]
end TaxLaw.CorporateEarningsLaw
