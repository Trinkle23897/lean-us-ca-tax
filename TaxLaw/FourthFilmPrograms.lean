import TaxLaw.PartialReimbursementOfProduction

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open StateCreditLaw Incentives

def diversityAwardRows (x : LightAndCamera) : List Finding :=
  let c := x.project.charges
  let a := x.application
  let small := c.typeOfWork == .independent && c.qualified ≤ 10000000
  let exempt := small || studioWorkplanException x
  let goals := instructionIf (!exempt)
  [ratioIf (!exempt) 96 100,ratioIf (!exempt && filmDiversityAward x) 4 100,
   goals "Optional plan reflecting California population must meet checklist within 30 days of letter.",
   goals "Set diversity goals for qualified wage roles.",
   goals "Set goals for workers outside qualified wages.",
   goals "Specify strategies to reach both goals and interim measures.",
   goals "Meet further regulatory requirements.",
   goals "Assess before principal photography. Commission reviews good faith and gives notice.",
   goals "File final attainment or good-faith assessment with voluntary aggregate race, ethnicity, gender, disability, veteran and ZIP data for both groups.",
   goals "Commission and GO-Biz develop review guidelines.",
   goals "Commission approves or rejects within federal and state law.",
   ratioIf small 100 100,ratioIf (studioWorkplanException x) 100 100,
   instructionIf (a.successorAfterExhaustionOrSixthYear && !exempt) "Apply current checklist instead of prior studio diversity rules."]

def careerProgramRows (x : LightAndCamera) : List Finding :=
  let duty := instructionIf true
  [duty "Expand nonprofit Career Pathways partners and access.",
   duty "Establish approval process for career nonprofits.",
   duty "Apply to fiscal agent during request for proposals.",
   duty "Commission or agent issues first request before first allocation.",
   dateIf true ⟨2027,7,1⟩ ++ duty "Initiate second request as needed by this date.",
   duty "Initiate subsequent requests when necessary.",
   duty "Commission approval requires nonprofit, audience, course and quality criteria.",
   duty "Proven entertainment training and job placement record.",
   duty "Focus on underserved trainees age 18 and older.",
   duty "Offer at least one eligible course type.",
   duty "Technical work eligible for qualified wages.",
   duty "Administrative and industry technical work.",
   duty "Film industry soft skills.",
   duty "Meet stakeholder-informed Commission training standards.",
   duty "Commission and agent weigh additional approval factors.",
   duty "Consider participant availability.",duty "Consider agent resources.",
   duty "Consider overlap of roles and student outreach.",duty "Consider industry labor needs.",
   duty "Set placement criteria before July 2026. One to four trainees supplement experienced hires." ++
     ratioIf true (screenBonus .fourth x) 10000 ++ amountIf true x.ledger.excludedTrainees,
   duty "From 2025 report annually online and to Legislature on spending, participation, projects, credits, employment by state and voluntary aggregate demographics through five years after graduation as available and lawful."]

def filmLegislativeReview : List Finding :=
  let duty := instructionIf true
  [duty "RTC §41 applies to both fourth-round credits.",
   duty "Assess legislative production and employment objectives.",
   duty "Maintain and expand California productions and quality jobs.",
   duty "Compete with other states and countries.",
   duty "Improve competitiveness over rounds 1 through 3.",
   duty "Legislative measures are nonexclusive.",
   duty "Count applicants by production type.",duty "Aggregate requests.",
   duty "Aggregate allocations.",duty "Total amounts certified for tax returns.",
   duty "Count budgeted jobs.",duty "Count funded relocations from other states and countries.",
   duty "Compare prior programs on production, allocations, jobs and relocation.",
   duty "Count dollars claimed as refunds.",
   dateIf true ⟨2028,5,1⟩ ++ duty "Analyst reports on outcomes including refundability to Assembly Revenue and Taxation, Senate Governance and Finance and public.",
   duty "Analyst may obtain all decided applications including denials.",
   duty "Obtain FTB sales and assignment filings.",
   duty "Obtain CDTFA §6902.5(c),(g) filings.",
   duty "Agencies provide further information needed on request despite §19542.",
   duty "Apply §§7056,7056.5,19542, UI §1094 and partner confidentiality rules.",
   duty "Publish only statistics concealing identities, returns, reports and deductible dividend percentages."]

def fourthScreenRows (corp : Bool) (x : LightAndCamera) : List Finding :=
  List.flatten [earlyFilmEntries corp .fourth x,disclosureRowsFilm .fourth x,filmApplicationRows .fourth x,
    filmRankingRows .fourth x,filmAuditsBeforeAward .fourth x,diversityAwardRows x,
    deniedOrReusedAwards .fourth x,careerProgramRows x,publicationOfFilmAward .fourth x,
    recentFilmPools .fourth x,limitedRefundRows corp x,if corp then [] else filmLegislativeReview]
end TaxLaw.CorporateEarningsLaw
