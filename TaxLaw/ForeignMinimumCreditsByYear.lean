import TaxLaw.ThreeBasesAndDrilling

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Alt (OverseasGroup)
deriving instance Repr, ToJson, FromJson for OverseasGroup

structure ForeignBasket59 where
  preCredit : Nat := 0
  netAlternative : Nat := 0
  netRegular : Nat := 0
  amti : Nat := 0
  amountAvailable : Nat := 0
  firstClaimSince1997 : Bool := false
  elect : Bool := false
  electedEarlier : Bool := false
  revoke : Bool := false
  consent : Bool := false
  highTaxTestRate28 : Bool := true
  deriving Repr, ToJson, FromJson

def election59 (x : ForeignBasket59) :=
  Alt.simplifiedForeign x.electedEarlier x.firstClaimSince1997 x.elect x.revoke x.consent

def personalAbroadAmount (x : ForeignBasket59) :=
  Alt.amtFTC false (election59 x) x.netAlternative x.netRegular x.amti x.preCredit x.amountAvailable

inductive Holder59 where
  | individual | child1g | estateOrTrust | regulated | realEstateFund | commonTrust | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure PersonalOptions59 where
  began : Nat := 2025
  holder : Holder59 := .individual
  basket : ForeignBasket59 := {}
  earning911 : Nat := 0
  costIncreaseOn5000 : Nat := 0
  passThroughAdjustment : Int := 0
  allocatedToBeneficiaries : Int := 0
  participation : Nat := 0
  totalParticipation : Nat := 1
  spend : Alt.Spend
  electionMeetsRequirements : Bool := false
  partnershipOrS : Bool := false
  electionByOwner : Bool := false
  revokeExpense : Bool := false
  expenseConsent : Bool := false
  sale1254 : Bool := false
  mine617d : Bool := false
  noRegularBenefitAnyYear : Bool := false
  deriving Repr, ToJson, FromJson

def voluntary59 (x : PersonalOptions59) : Nat :=
  let s := x.spend
  Alt.amountElected (!x.partnershipOrS || x.electionByOwner)
    (x.electionMeetsRequirements && s.paidOrIncurred.valid && s.paidOrIncurred.year≥2025 &&
       Alt.qualified2025 s.k && s.returnYear==x.began && x.began≥s.paidOrIncurred.year)
    x.revokeExpense x.expenseConsent s.electedByOwner s.otherwiseDeductible

def foreignBasketRows (x : PersonalOptions59) : List EstimateLine :=
  let b := x.basket
  let valid := x.began≥1998 && !(b.firstClaimSince1997 && b.electedEarlier)
  let elected := valid && election59 b
  let credit := personalAbroadAmount b
  let fund := x.holder == .regulated || x.holder == .realEstateFund
  let common := x.holder == .commonTrust
  [baseLine valid credit,baseLine valid credit,baseLine valid b.preCredit,
   baseLine (valid && !elected) b.netAlternative,
   [clause valid False (.rate (if b.highTaxTestRate28 then 28 else 26) 100)],
   baseLine valid b.preCredit,baseLine elected credit,
   taxLine elected "Replace the foreign minimum base with regular foreign income.",
   [clause (elected && b.amti>0) False (.rate (min b.netRegular b.amti) b.amti)],
   baseLine elected b.netRegular,baseLine elected b.amti,
   taxUnless (valid && b.elect) (!b.firstClaimSince1997) "Start the simplified limitation election.",
   taxUnless (valid && b.electedEarlier) (b.revoke && b.consent) "Continue the prior election.",
   taxLine true "Subsection (b) repealed.",
   taxLine (x.holder == .estateOrTrust) "Apply subchapter J with separate minimum tax adjustments.",
   signedLine (fund || common) x.passThroughAdjustment,
   signedLine fund x.allocatedToBeneficiaries ++ signedLine fund (x.passThroughAdjustment-x.allocatedToBeneficiaries),
   signedLine (common && x.totalParticipation>0 && x.participation≤x.totalParticipation)
     ((x.passThroughAdjustment*x.participation).tdiv x.totalParticipation),
   signedLine true x.passThroughAdjustment]

def optionalCosts59 (x : PersonalOptions59) : List EstimateLine :=
  let s := x.spend
  let amount := voluntary59 x
  let elected := amount>0
  let a := Alt.allocate s.k amount s.paidOrIncurred s.returnYear
  let k := fun typ => baseLine (elected && typ==s.k) amount
  let child := x.holder == .child1g
  let capped := child && !Alt.displacedChildLimit x.began
  let inflation := capped && x.began>1998
  let add := if inflation then 50*((x.costIncreaseOn5000+25)/50) else 0
  [baseLine elected a.1 ++ missingEstimate (x.electionMeetsRequirements && s.paidOrIncurred.year<2025)
     "Apply the expenditure definition effective when incurred.",
   baseLine elected amount,k .circulation,k .researchDomestic,k .drilling,k .development,k .exploration,
   baseLine elected a.2,baseLine elected amount,
   taxUnless x.revokeExpense (!x.expenseConsent) "Revoke the expenditure election.",
   taxUnless (x.partnershipOrS && x.electionMeetsRequirements) (!x.electionByOwner) "Elect on the owner's share.",
   baseLine (elected && x.sale1254 && (s.k == .drilling || s.k == .development || s.k == .exploration))
     (amount-a.2),
   baseLine (elected && x.mine617d && s.k == .exploration) (amount-a.2),
   baseLine elected amount ++ taxLine elected "Exclude the elected portion from §§56 and 57.",
   taxLine true "Subsection (f) repealed.",
   taxLine x.noRegularBenefitAnyYear "The Secretary may adjust items without a regular tax benefit.",
   taxLine true "Reapply partnership and S corporation basis and at-risk limits with §§56–58 adjustments.",
   taxLine true "Keep regular exempt-income status outside this part.",
   baseLine capped (x.earning911+5000+add) ++ taxLine (child && !capped) "Displaced under §55(d)(4).",
   baseLine capped x.earning911,baseLine capped 5000,baseLine inflation add,baseLine inflation 5000,
   numbers inflation 1997,baseLine inflation 50]

structure CoveredCompany59 where
  began : Nat
  history : Corp.Group
  groupTests : OverseasGroup
  excludedPassThrough : Bool := false
  newOwnership : Bool := false
  sufficientYearsBelow : Bool := false
  releasedBySecretary : Bool := false
  credit : Alt.ForeignCredit
  elect901 : Bool := false
  cfcShareOnBooks : Bool := true
  cfcSharePaid : Bool := true
  domesticShareOnBooks : Bool := true
  domesticSharePaid : Bool := true
  aggregateCurrentCFC : Nat := 0
  deriving Repr, ToJson, FromJson

def historyOK59 (q : CoveredCompany59) :=
  let g := q.history
  2023≤q.began && q.began≤2026 && g.start≥2020 && g.start+g.history.length==q.began &&
    g.foreignParented==Alt.foreignGroup q.groupTests &&
    g.history.all (fun a => 1≤a.months && a.months≤12) &&
    g.releasedFrom.isSome == Alt.released q.newOwnership q.sufficientYearsBelow q.releasedBySecretary &&
    g.releasedFrom.all (fun y => 2023≤y && y≤q.began)

def qualifyingYears59 (q : CoveredCompany59) :=
  [2022,2023,2024,2025].filter (fun y => y<q.began && Corp.historical q.history y)

def inCAMT (q : CoveredCompany59) :=
  historyOK59 q && !q.excludedPassThrough && !(qualifyingYears59 q).isEmpty

def subjectRows59 (q : CoveredCompany59) : List EstimateLine :=
  let valid := historyOK59 q
  let ofGroup := valid && q.history.foreignParented
  let g := q.groupTests
  let yrs := qualifyingYears59 q
  let subject := inCAMT q
  let chosen := taxUnless subject q.excludedPassThrough "Applicable corporation."
  let released := valid && q.history.releasedFrom.isSome
  let relief := fun a => taxLine (released && !subject && a) "The Secretary's release applies."
  let member := fun a => taxLine (ofGroup && a) "Foreign-parented group."
  let guide := taxLine true
  [chosen ++ missingEstimate (!valid) "Reconcile the group, months of each year and Secretary's release.",
   chosen, numbers subject (yrs.headD 0), numbers subject (yrs.headD 0),
   chosen, taxLine subject "Annualized three-year average exceeds one billion.",
   member subject,member subject,baseLine (ofGroup && subject) 100000000,
   relief true,relief true,relief q.newOwnership,relief q.sufficientYearsBelow,relief q.releasedBySecretary,
   numbers (released && subject) (yrs.headD 0),
   guide "Group §52 employers and omit partnership and benefit-plan adjustments.",
   numbers (valid && q.history.history.length<3) q.history.history.length,
   numbers valid (q.history.history.filter (fun a => a.months<12)).length,
   guide "Include predecessors.",
   taxLine ofGroup "Use worldwide AFSI before the separate domestic test.",
   member true,member (g.domesticCorporationOrForeignUSBusiness && g.foreignCorporation),
   member g.sameFinancialStatement,member true,member g.foreignParent,
   member (g.noCommonParent && g.deemedForeignParentBySecretary),
   guide "Treat a foreign corporation's U.S. business as a separate domestic subsidiary.",
   guide "The Secretary applies the statutory grouping principles.",
   member (g.noCommonParent && g.deemedForeignParentBySecretary),member true,member true,
   guide "Apply the regulations and authorized guidance.",
   guide "Simplification and ownership-change guidance are delegated."]

def foreignBookCredit (q : CoveredCompany59) : Alt.Credited :=
  let f := q.credit
  let p := Alt.eligibleForeign q.domesticShareOnBooks q.domesticSharePaid f.parentEligible
  let s := Alt.eligibleForeign q.cfcShareOnBooks q.cfcSharePaid f.shareOfEligibleCFCTax
  Alt.credit59 (inCAMT q && q.elect901) q.aggregateCurrentCFC
    {f with parentEligible := p,shareOfEligibleCFCTax := s}

def companyCreditRows (q : CoveredCompany59) : List EstimateLine :=
  let tape := q.credit.old
  let ok := inCAMT q && q.elect901 && tape.length==5 &&
            (tape.take (2028-q.began)).sum==0
  let c := foreignBookCredit q
  let m := baseLine ok
  let f := ok && q.cfcShareOnBooks && q.cfcSharePaid
  let d := ok && q.credit.domestic && q.domesticShareOnBooks && q.domesticSharePaid
  [m c.total ++ missingEstimate (inCAMT q && q.elect901 && !ok) "Check five years of eligible CFC taxes.",
   m (c.current+c.previous),baseLine f q.credit.shareOfEligibleCFCTax,
   baseLine f c.current,baseLine f c.current,m c.ceiling,baseLine d c.directTaxes,
   baseLine d c.directTaxes,baseLine d c.directTaxes,m c.previous ++ m c.expires ++ m c.next.sum,
   taxLine true "Apply foreign-tax guidance and redeterminations."]

structure PersonalAndCorporate59 where
  options : PersonalOptions59
  company : CoveredCompany59
  deriving Repr, ToJson, FromJson

def paragraphs59 (p : PersonalAndCorporate59) :=
  foreignBasketRows p.options ++ optionalCosts59 p.options ++ subjectRows59 p.company ++ companyCreditRows p.company

def companyChecks59 (domestic : Nat) : CoveredCompany59 :=
  {began := 2025,history := (MinimumLaw.billion true domestic).1,
   groupTests := ⟨true,true,true,true,false,false⟩,
   credit := ⟨true,15000,40000,[0,0,0,6000,10000]⟩,
   elect901 := true,aggregateCurrentCFC := 300000}

def basketChecks59 : PersonalAndCorporate59 :=
  ⟨{spend := allowance56.spend},companyChecks59 100000000⟩

theorem domestic_test_and_foreign_carry :
    ¬inCAMT (companyChecks59 99999999) ∧
    let c := foreignBookCredit (companyChecks59 100000000)
    (c.current,c.previous,c.directTaxes,c.next.sum) = (40000,5000,15000,11000) := by decide +kernel

theorem no_current_threshold_year (p : CoveredCompany59) (y : Nat) :
    y ∈ qualifyingYears59 p → y < p.began := by
  simp only [qualifyingYears59,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq]
  intro h
  exact h.2.1

theorem both_credit_bases59 (p : PersonalAndCorporate59) :
    (paragraphs59 p).length = 88 := by rfl

end TaxLaw.IncomeDeductionsLaw
