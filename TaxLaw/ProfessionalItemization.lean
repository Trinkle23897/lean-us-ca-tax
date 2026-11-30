import TaxLaw.TaxableIncomeAndAgeDeductions

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

/-- The ledger excludes the separately tested teaching and workplace items. -/
structure ItemizedTests67 where
  began : Nat
  base : ReceiptsLaw.Floor
  entity : Definitions.Entity
  traded : Bool
  continuous : Bool
  instructor : Definitions.Instructor
  recordedAbove62 : Nat
  handicap190 : Bool := false
  necessaryWorkplaceCare : Bool := false
  workExpense162 : Nat := 0
  costsOnlyOfAdministration : Nat := 0
  allowances642_651_661 : Nat := 0
  deriving Repr, ToJson, FromJson

def adjustedTrust67 (q : ItemizedTests67) : Int :=
  if q.entity.estateOrTrust then
    ReceiptsLaw.trustAdjusted (q.base.agi,q.costsOnlyOfAdministration,q.allowances642_651_661)
  else q.base.agi

def extraProfessional67 (q : ItemizedTests67) :=
  Definitions.supplementalEducator q.began q.instructor q.recordedAbove62

def workplace67 (q : ItemizedTests67) :=
  ReceiptsLaw.impairment q.handicap190 q.necessaryWorkplaceCare (q.workExpense162>0)

def classifiedWork67 (q : ItemizedTests67) : ReceiptsLaw.Floor :=
  let category := workplace67 q
  ⟨adjustedTrust67 q,(.educator,extraProfessional67 q)::(category,q.workExpense162)::q.base.amounts⟩

def businessDeductions67 (q : ItemizedTests67) : List EstimateLine :=
  let e := q.entity
  let current := q.began==2026
  let ok := (q.began==2025 || current) &&
    e.continuousPublicOfferingOrRegularEstablishedMarketTrades == (q.traded || q.continuous) &&
    q.recordedAbove62≤deductibleClassroom q.began q.instructor &&
    q.base.amounts.all (fun (k,_) => k != .educator && k != .impairment190b3necessaryAtWork162)
  let ledger := classifiedWork67 q
  let amount := ReceiptsLaw.allowedBy67 false current ledger
  let part := fun k => baseLine ok ((ledger.amounts.filter (fun p => p.1==k)).map Prod.snd).sum
  let holders := min 500 (e.netRedemptionAndRegulatedLowerRequirement.getD 500)
  let fund := ok && e.regulatedInvestmentCompany
  let traded := fund && (q.traded || q.continuous || e.minimumHoldersThroughoutYear≥holders)
  let claim := fun a => taxLine (traded && a) "Publicly offered RIC."
  let trust := ok && e.estateOrTrust
  let reduce := signedLine trust (adjustedTrust67 q)
  let work := baseLine (ok && workplace67 q == .impairment190b3necessaryAtWork162) q.workExpense162
  let instr := baseLine (ok && current) (extraProfessional67 q)
  [installmentLine ok amount.1 ++ missingEstimate (!ok)
     "Check public offering tests. Separate the educator and workplace expenses and subtract any above-the-line amount.",
   installmentLine ok amount.2,
   part .interest163,part .taxes164,part .casualtyTheftOrGaming165,part .charity170or642c,part .medical213,
   part .impairment190b3necessaryAtWork162,part .estate691c,part .personalAssetShortSale,part .claim1341,
   part .annuity72b3,part .bond171,part .cooperative216,instr,
   taxLine (ok && Definitions.antiBypass e) "Require regulations and reports preventing indirect deductions.",
   claim true,claim true,claim true,claim q.continuous,claim q.traded,
   claim (e.minimumHoldersThroughoutYear≥holders),numbers (fund && e.netRedemptionAndRegulatedLowerRequirement.isSome) holders,
   taxLine (ok && !Definitions.antiBypass e) "Outside the indirect-deduction mandate.",
   taxLine (ok && e.cooperativeOrREIT) "Cooperative or REIT exception.",
   taxUnless trust e.regulationsCoverFiduciary "Fiduciary exception.",
   work,work,work,reduce,baseLine trust q.costsOnlyOfAdministration,
   baseLine trust q.allowances642_651_661,reduce,
   taxLine ok "Apply before the §162(a) dollar limit.",
   instr,instr,instr,baseLine (ok && current) q.instructor.nonathleticPEAndOtherInstructionOnly,
   taxLine (ok && current) "Permit instructional use outside the classroom.",
   baseLine (ok && current && q.instructor.job == .interscholasticSportsAdministratorOrCoach) (extraProfessional67 q),
   installmentLine ok amount.1]

def workInSchool67 : ItemizedTests67 :=
  {began := 2026,base := ⟨55650,[(.other,1700)]⟩,entity := ReceiptsLaw.managedFund 499,traded := false,
   continuous := false,instructor := preschool62 3,recordedAbove62 := 350}

theorem disjoint_educator_amounts (y : Nat) (x : Definitions.Instructor) :
    deductibleClassroom y x + Definitions.supplementalEducator y x (deductibleClassroom y x) ≤
      (x.pedagogicalCurriculumOrStudentDevelopment162+x.qualifyingClassroomCost162+
         x.nonathleticPEAndOtherInstructionOnly)-x.taxFreeOrReimbursed := by
  have h : deductibleClassroom y x ≤ OrdinaryBase.allInstruction x := by
    unfold deductibleClassroom OrdinaryBase.aboveTeacher OrdinaryBase.allInstruction
    dsimp only
    split <;> split <;> omega
  unfold OrdinaryBase.allInstruction at h
  unfold Definitions.supplementalEducator
  split <;> omega

theorem nongovernment_preschool_itemizes :
    ReceiptsLaw.allowedBy67 false true (classifiedWork67 workInSchool67) = (0,5000) := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
