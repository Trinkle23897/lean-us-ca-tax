import TaxLaw.PublicProgramDuty
import TaxLaw.CompensatedReceipts
import TaxLaw.SafetyAnnuity
import TaxLaw.HomeConservation
import TaxLaw.RescueAndRetirement

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

def specifiedGrant (g : Aid.Grant) (p : Aid.Program) :=
  let a := Aid.covers false [p] g
  baseLine a g.amount ++ missingEstimate (!g.evidence && g.program == p) "Verify the program and statutory purpose"

def guaranteedRows (pilot : Bool) (x : Aid.Grant) : List EstimateLine :=
  [specifiedGrant x (if pilot then .guaranteedPilotWic18997 else .wic8161),
   quarterDate pilot ⟨2026,7,1⟩ ++ quarterDate true ⟨2027,1,1⟩]

def privateMemorial (x : Aid.Grant) : List EstimateLine :=
  [specifiedGrant x .virginiaTechFromHokieMemorial,
   taxLine (x.program == .virginiaTechFromHokieMemorial) "Applies across tax years"]

def trustAccountRows (x : Aid.Grant) : List EstimateLine :=
  let ok := Aid.covers false [.HOPEdepositAndReturns,.HOPEwithdrawByEligibleYouth] x
  [baseLine ok x.amount,specifiedGrant x .HOPEdepositAndReturns,
   specifiedGrant x .HOPEwithdrawByEligibleYouth,taxLine ok "Omit from earned income for CalEITC and YCTC"]

structure AidedPayment where
  amount : Aid.Grant
  administrator : Option ExclusionLaw.ReportFacts
  perRecipient : List Nat
  deriving Repr, ToJson, FromJson

def reportFinding (x : AidedPayment) (m : ExclusionLaw.Measure) :=
  let valid := x.administrator.bind (ExclusionLaw.reportOK m)
  taxLine (valid == some true) "Reporting obligation satisfied" ++
   taxLine (valid == some false) "Reporting requirements unmet" ++
   missingEstimate valid.isNone "Check report independently of the grant exclusion"

def aidToStudent (college : Bool) (p : AidedPayment) : List EstimateLine :=
  let g := p.amount
  let pay := specifiedGrant g
  let intake := Aid.covers false [.postsecondaryCares3504Or18004,.postsecondaryCAA314Or277,.postsecondaryARPA2003] g
  let measure := numbers true p.perRecipient.length ++ baseLine true p.perRecipient.sum
  if college then
    [pay .college32527a3G,taxLine true "Relief for community college students affected by COVID-19",
     measure,reportFinding p .communityCollegeCOVIDRelief,quarterDate true ⟨2027,12,1⟩]
  else
    [baseLine intake g.amount,pay .postsecondaryCares3504Or18004,pay .postsecondaryCAA314Or277,
     pay .postsecondaryARPA2003,taxLine true "Section 41 legislative evaluation",
     taxLine true "Postsecondary pandemic relief",measure,
     quarterDate true ⟨2028,11,1⟩ ++ reportFinding p .postsecondaryPandemicRelief,quarterDate true ⟨2028,12,1⟩]

def energyTransfers (p : AidedPayment) : List EstimateLine :=
  let g := p.amount
  let a := Aid.covers false [.elective6417] g
  let b := Aid.covers false [.transfer6418] g
  [specifiedGrant g .elective6417 ++ taxLine a "Apply 6417(c)(1)(C),(D)",
   specifiedGrant g .transfer6418,taxLine b "Apply 6418(c)(1)(A),(B)",
   baseLine b g.considerationPaid6418 ++ taxLine b "Disallow deduction of consideration",
   taxLine b "Include value of credit to transferee in payment definition",
   taxLine true "Section 41 findings for individual and corporate conformity",
   taxLine true "Encourage California clean energy investment and construction",
   taxLine true "Gather California taxpayer data for both federal elections",
   quarterDate true ⟨2029,11,1⟩ ++ reportFinding p .cleanEnergyCAInvestmentAndConstruction,
   quarterDate true ⟨2031,12,1⟩]

def aided (source : Aid.Program) : AidedPayment :=
  let g : Aid.Grant :=
    {program := source, evidence := true, start := ⟨2026,1,1⟩, received := ⟨2026,6,30⟩,
     amount := 9000, considerationPaid6418 := if source == .transfer6418 then 8800 else 0}
  ⟨g,some (ExclusionLaw.reportFiled 2028 1),[9000,5700,4900]⟩

theorem program_closes_before_repeal :
    let g := (aided .guaranteedPilotWic18997).amount
    Aid.covers false [g.program] g ∧
    Aid.covers false [g.program] {g with received := ⟨2026,7,1⟩} = false ∧
    Aid.covers false [.wic8161] {g with program := .wic8161,received := ⟨2026,7,1⟩} := by decide +kernel

def utilityRows (e : ExclusionLaw.Effort) : List EstimateLine :=
  let r := e.grant
  let tag := match r.device with
    | .closet .. | .urinal .. => 1 | .washer .. => 2 | .recycleWaterNecessary13553Or13554 => 3 | _ => 0
  let ok := ExclusionLaw.qualifiesDevice false e
  let part := fun n => baseLine (ok && tag == n) r.dollars
  [baseLine ok r.dollars ++ taxLine ok "Agency price adjustment or refund",part 1,part 2,part 3]

inductive RepaymentPlan where
  | based1098e | contingent1087ee | other
  deriving Repr, ToJson, FromJson, DecidableEq

def canceledLoans (x : Nat × RepaymentPlan × Nat) : List EstimateLine :=
  [baseLine (x.1 ≥ 2014 && x.2.1 == .based1098e) x.2.2,
   baseLine (x.1 ≥ 2017 && x.1 < 2022 && x.2.1 == .contingent1087ee) x.2.2]

-- Gross amounts here are federal exclusions solely under the referenced
-- paragraphs. Any independent California exclusion must be tested separately.
def healthConformity (x : Nat × Nat) : List EstimateLine :=
  [baseLine (x.1>0) x.1 ++ taxLine (x.1>0) "Section 106(d) HSA exclusion unavailable",
   baseLine (x.2>0) x.2 ++ taxLine (x.2>0) "Section 106(g) QSEHRA rule unavailable"]

def guardCase (g : Uniform.Guard) : List EstimateLine :=
  let duty := g.chapter850DeathOnDutyGuardOrNavalMilitia
  let person := duty && g.survivingSpouseOrDesignee
  [baseLine (g.year ≥ 2005 && person) g.amount,taxLine true "Military and Veterans Code 850",
   baseLine duty g.amount,taxLine person "Eligible surviving spouse or designated beneficiary"]

inductive DeathPayment where
  | officer (p : Proceeds.SafetyOfficer)
  | astronaut (w : ProtectedLaw.DeceasedWorker)
  | employer (d : Proceeds.Death)
  deriving Repr, ToJson, FromJson

def officerCase (p : DeathPayment) : List EstimateLine :=
  let o := match p with | .officer q => some q | _ => none
  let w := match p with | .astronaut q => some q | _ => none
  let d := match p with | .employer q => some q | _ => none
  let officer := o.bind (ProtectedLaw.officerAmount true)
  let eligible := w.any (fun q => q.astronautInLineOfDuty && q.died.year ≥ 2003 && q.calendarYearPaid ≥ 2003)
  let worker := w.bind ProtectedLaw.byOccupation
  let company := (d.filter Proceeds.complete).map (Proceeds.proceeds .individualCA)
  [taxLine true "California modifications to IRC 101",
   baseLine officer.isSome (officer.getD 0) ++ missingEstimate (o.isSome && officer.isNone) "Verify death date and annuity",
   taxLine (o.any (fun q => q.died.valid && q.died.stamp<19961231 && Proceeds.official false q)) "Exclude pre-1997 death from PL 107-15 extension",
   taxLine (o.any (fun q => q.died.valid && q.died.year≤1996 && q.yearPaid ≥ 2002)) "Apply 2005 amendment",
   baseLine (eligible && worker.isSome) (worker.getD 0),
   taxLine eligible "Astronaut amendment applies",
   quarterDate d.isSome ⟨2010,1,1⟩ ++
   baseLine company.isSome ((company.map Proceeds.Amount.excluded).getD 0) ++
   missingEstimate (d.isSome && company.isNone) "Verify issue date, insurance status and policy changes"]

def compensation1999 (x : Aid.Grant) : List EstimateLine :=
  [specifiedGrant x .californiaAB110of1999,taxLine (x.start.year ≥ 1999) "Covered year"]

def disabledServiceRows (ca : Bool) (x : ProtectedLaw.AidPay) : List EstimateLine :=
  let resolved := ProtectedLaw.responderPay x
  let amount := resolved.getD (0,1)
  let eligible := resolved.isSome
  let result := [clause eligible False (Effect.fractionalDollars amount.1 amount.2)]
  let service := x.job != .other
  let recurring := x.alsoRelatedPeriodic104a1PaymentsEndingAtRetirementAge
  let yearly := [clause eligible False (Effect.fractionalDollars (365*recurring) amount.2)]
  if ca then
    [result,taxLine (x.taxYearStarting ≥ 2027) "Adopt section 139C"]
  else
    [result,baseLine eligible x.relatedPensionOrAnnuityOtherwiseIncludible,
     taxLine (3 ≤ x.clause402c8B && x.clause402c8B ≤ 6) "Eligible retirement plan",
     taxLine service "Qualified first responder service",taxLine eligible "Annual disability ceiling",
     yearly,baseLine eligible recurring,baseLine eligible recurring,
     taxLine (eligible && recurring>0) "Related to qualified service",
     taxLine (eligible && recurring>0) "Periodic amounts end at retirement age",
     [clause (eligible && x.portionDaysOfPrecedingTwelveMonths?.isSome) False (.rate 365 amount.2)],
     taxLine service "Officer, firefighter, paramedic or EMT"]

def volunteerRows (x : Uniform.Volunteer) : List EstimateLine :=
  let ok := (ProtectedLaw.stipend x).isSome
  let v := Uniform.volunteerEffect x
  let n := baseLine ok
  [n v.1,n x.qualifiedTaxBenefit,n (Uniform.paymentLimit x),
   taxLine ok "Coordinate deductions",n v.2.1,n v.2.2,taxLine ok "Use qualified benefits",
   n x.qualifiedTaxBenefit,n x.localPayment,n (50*x.monthsServed),
   taxLine (x.memberFireOrMedicalOrganization && x.requiredLocalServicesWrittenAgreement) "Qualified volunteer organization",
   taxLine x.memberFireOrMedicalOrganization "Local firefighting or emergency medical services",
   taxLine x.requiredLocalServicesWrittenAgreement "Required by written state or local agreement"]

end TaxLaw.IncomeDeductionsLaw
