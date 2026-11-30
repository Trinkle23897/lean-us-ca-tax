import TaxLaw.CompanyBusinessTests

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open EnterpriseLaw
open CodeConstructionLaw (Plan Judgments clause readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

-- Each annual question concerns the corporation for the year shown.
-- Optional records attach a registration history or a separate
-- comparison with the short-lived 1999 second-year provision.
structure AnnualFloor where
  subject : SubjectFirm
  calendar2025CoverageConfirmed : Bool
  registrations : Option Presence := none
  comparison1999 : Option CorpContact.OldFormation := none
  increase : Option Increase := none
  deriving Repr, FromJson, ToJson
def minimumContacts (x : AnnualFloor) :=
  let c := x.subject
  let a := c.activities
  x.calendar2025CoverageConfirmed && a.daysInYear > 0 && a.daysInYear ≤ 365 &&
    !(a.incorporatedHere && a.qualifiedHere) &&
    !(a.noBusinessDuringShortYear && (a.activeForProfit || a.sales.here > 0 || a.payroll.here > 0)) &&
    x.registrations.all (fun p => (endpoints p).any (fun term =>
      term.1 ≤ 20251231 && term.2.all (fun d => d ≥ 20250101) &&
      a.incorporatedHere == p.incorporationCA.any (fun d => d.stamp ≤ 20251231) &&
      a.qualifiedHere == p.qualificationCA.any (fun d => d.stamp ≤ 20251231)))
def minimumCurrent (x : AnnualFloor) : Option Nat :=
  if minimumContacts x then some (minimumFor x.subject) else none
def minimumDetails (x : AnnualFloor) : List Finding :=
  let c := x.subject
  let a := c.activities
  let e := c.exclusions
  let ok := minimumContacts x
  let term := x.registrations.bind endpoints
  let due := minimumCurrent x
  let linked := ok && (a.incorporatedHere || a.qualifiedHere || c.doingHere)
  let managed := linked && !e.otherwiseExempt && !Corp.shortYear a
  let coop := e.coopPost1993FirstCertifiedTaxableYear.any (fun y => y ≤ 2025 && 2025 < y+5)
  let gold := match e.businessWhenFormed with | .gold _ => true | _ => false
  let specialMine := due == some 25
  let historical := x.comparison1999.filter (fun t => t.originalDue.valid)
  let old := historical.bind CorpContact.oldRule
  let receipts := historical.map (fun t => CorpContact.groupNet t.group)
  let m := e.military
  let active := m.any (fun r => r.soleOwnerActiveDeploymentUnderCombatOrDomesticDefenseOrder &&
      !r.trainingOrProcessingOnly && !r.permanentStationChange)
  let deployed := managed && m.any (Franchise.deployment 2025)
  let relieved := fun b => amountIf (managed && b) 0
  let through := ((term.bind Prod.snd).map toString).getD "open end"
  [optionalAmount due ++ instructionIf (ok && term.isSome)
     s!"Registration interval {(term.map Prod.fst).getD 0} through {through}." ++
     reviewIf (!ok) "Reconcile formation, qualification, trade, cessation and the taxable year.",
   instructionIf managed "Subject to the minimum unless a specific exception applies.",
   instructionIf (managed && a.incorporatedHere) "Incorporated here.",
   instructionIf (managed && a.qualifiedHere) "Qualified here.",
   instructionIf (managed && c.doingHere) "Doing business here.",
   relieved (e.creditUnion || coop),relieved e.creditUnion,relieved coop,
   amountIf (due == some 800) 800,amountIf specialMine 25,
   amountIf (specialMine && gold) 25,amountIf (specialMine && !gold) 25,
   instructionIf specialMine "Disregard nonmining work when testing mining inactivity.",
   optionalAmount (old.map Prod.fst),
   balanceIf receipts.isSome (receipts.getD 0),
   instructionIf historical.isSome "Group business and nonbusiness receipts less returns and allowances.",
   optionalAmount (historical.map (·.reasonableEstimate)),
   instructionIf (historical.any (fun t => t.form != .general || t.subsidiary)) "Excluded from the 1999 provision.",
   optionalAmount (old.map (·.2.1)) ++ optionalDate (old.bind (·.2.2)),
   relieved (Corp.firstYear a && !e.excludedFromFirstYearUnderF2),
   instructionIf (managed && e.excludedFromFirstYearUnderF2) "Excluded entity under subdivision (f)(2).",
   instructionIf (managed && a.reorganizedSolelyToAvoid) "Avoidance-only reorganization bars first-year relief.",
   relieved e.oldDomesticDissolutionBeforeYearNeverResumed,
   optionalAmount (x.increase.map (fun y => 11*y.atStartOfCalendarYear/10)) ++
     instructionIf (x.increase.any (fun y => !permittedIncrease y)) "Increase exceeds the calendar-year limit.",
   amountIf deployed 0,
   instructionIf (CorpContact.mayDefineCessation 2025) "FTB may regulate cessation of operations.",
   instructionIf (managed && m.isSome) "Apply the deployment, operating loss and small business definitions.",
   instructionIf (managed && active) "Sole owner called to duty under a qualifying order.",
   instructionIf (managed && m.any (·.trainingOrProcessingOnly)) "Temporary training or processing excluded.",
   instructionIf (managed && m.any (·.permanentStationChange)) "Permanent change of station excluded.",
   balanceIf (managed && m.any (fun r => r.net24341 < 0)) ((m.map (·.net24341)).getD 0),
   optionalAmount ((m.filter (fun r => managed && r.totalCAIncome ≤ 250000)).map (·.totalCAIncome)),
   dateIf (managed && m.isSome) ⟨2030,1,1⟩]

def nonprofitDetails (x : Request) : List Finding :=
  let r := unpaid x
  let eligible := r.any (fun t => t.statusAsOf != .barred)
  let restored := r.any (fun t => t.statusAsOf == .undone)
  let covered := x.stillUnpaidMinimum23153WithAdditions+x.stillUnpaid19141Penalty
  [amountIf (eligible && !restored) covered ++ reviewIf r.isNone "Check request, dissolution and review dates.",
   instructionIf eligible "Qualified nonprofit and claim year.",
   instructionIf (eligible && (applicant x).formEligible) "Eligible California or qualified foreign nonprofit charter.",
   instructionIf (eligible && x.operatedAndLostFTBStatus23777a) "Prior FTB revocation.",
   instructionIf (eligible && x.operatedAndLostIRSStatus6033j) "Prior IRS revocation.",
   instructionIf (eligible && x.neverActiveFromIncorporationHere) "Inactive since incorporation.",
   optionalAmount (r.map (·.remaining)) ++ amountIf eligible covered,
   dateIf eligible x.writtenRequestFiled,
   dateIf eligible (anniversary x) ++
     instructionIf (r.any (fun a => a.statusAsOf == .conditional)) "Abatement conditional on timely dissolution.",
   amountIf restored covered,
   instructionIf r.isSome "FTB prescribes implementing rules outside Government Code Chapter 3.5."]

inductive MinimumQuestionCA where
  | minimum23153 (x : AnnualFloor)
  | relief23156 (x : Request)
  deriving Repr, FromJson, ToJson
def minimumForCompanyPlan : MinimumQuestionCA → Plan Effect
  | .minimum23153 x => ⟨"23153",minimumDetails x⟩
  | .relief23156 x => ⟨"23156",nonprofitDetails x⟩
abbrev companyAnnualFloorRule := readPlan minimumForCompanyPlan
theorem companyAnnualFloor_cases (k : String) (q : MinimumQuestionCA) (v : Judgments Effect) :
    resolve (companyAnnualFloorRule k) q = some v ↔ permits (companyAnnualFloorRule k) q v :=
  prescribed_effect _ _ _

def militaryCase (income : Nat) (net : Int) : AnnualFloor :=
  let a := (stable ⟨.operating,false⟩).company.state.activities
  let r : Franchise.Military := ⟨true,false,false,income,net,false⟩
  ⟨⟨a,true,{Franchise.ordinary with military := some r}⟩,true,none,some yearTwo,some ⟨800,881⟩⟩
theorem deployed_owner_boundaries :
    minimumCurrent (militaryCase 250000 (-1)) = some 0 ∧
    minimumCurrent (militaryCase 250001 (-1)) = some 800 ∧
    minimumCurrent (militaryCase 250000 0) = some 800 ∧
    Franchise.deployment 2030 ⟨true,false,false,250000,-1,false⟩ = false := by decide +kernel
theorem restarting_restores_only_covered :
    (unpaid (remission false)).map (·.remaining) = some 250 ∧
    (unpaid (remission true)).map (·.remaining) = some 1300 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
