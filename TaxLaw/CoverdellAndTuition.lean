import TaxLaw.DisabilityAccountYear
import TaxLaw.TuitionGiftAndIncome
import TaxLaw.EducationAccountConditions

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open EntityIncomeLaw

structure FamilyEducation where
  tuition : TuitionYear
  donor : TaxExempt.EducationContribution
  account : AccountMaintenance
  trusteeAcceptable : Bool := true
  noLifeInsurance : Bool := true
  assetsSeparateOrPooledAsPermitted : Bool := true
  donorPriorYearDepositByUnextendedDueDate : Bool := false
  personalDistribution : Savings.Facts
  separateQualifiedHigher : Nat := 0
  payment529onBehalf : Nat := 0
  elementaryOrSecondaryUnderStateLaw : Bool := false
  instructionalAndTuition : Nat := 0
  roomOtherRequiredOrProvidedBySchool : Nat := 0
  familySchoolComputer : Nat := 0
  noneducationalGamesInComputer : Nat := 0
  rollover : Option ChangedAccount := none
  survivorFamilyReceivesAccount : Bool := false
  militaryReceivedWithinYear : Nat := 0
  militaryAlreadyToRothOrESA : Nat := 0
  militaryToThisESA : Nat := 0
  deriving Repr, ToJson, FromJson

namespace FamilyEducation
def accountOK (x : FamilyEducation) :=
  x.account.qualifyingStatusOfAccount && x.trusteeAcceptable && x.noLifeInsurance &&
    x.assetsSeparateOrPooledAsPermitted
def military (x : FamilyEducation) :=
  min x.militaryToThisESA (x.militaryReceivedWithinYear-x.militaryAlreadyToRothOrESA)
def computer (x : FamilyEducation) :=
  if x.elementaryOrSecondaryUnderStateLaw then x.familySchoolComputer-x.noneducationalGamesInComputer else 0
def privateCost (x : FamilyEducation) :=
  x.separateQualifiedHigher+x.payment529onBehalf+
    if x.elementaryOrSecondaryUnderStateLaw then x.instructionalAndTuition+
      x.roomOtherRequiredOrProvidedBySchool+x.computer else 0

/-- Compute the cost shared with §529 only once. The remaining ESA-only
    costs are supplied net of credits and tax-free assistance. -/
def divided (x : FamilyEducation) (ca : Bool) : Option (Nat × Nat) := do
  let y := x.tuition
  let p := x.personalDistribution
  guard (x.accountOK && y.year==p.date.year && schoolFactsOK p && y.study.otherESADistribution==p.total)
  guard (y.rollover.isNone && y.roth.isNone && y.refund.isNone)
  let q ← y.qualifies ca
  let s := y.study.commonCostsToESA
  let r := ((x.rollover.map ESAtransfer).map (·.1)).getD 0
  guard (s+r≤p.total)
  return (q,min p.total (s+r+x.privateCost))

def both (x : FamilyEducation) (ca : Bool) : Option (Savings.Charge × Savings.Charge) := do
  let (tuition,esa) ← x.divided ca
  return (Savings.charge ca x.tuition.payment tuition, Savings.charge ca x.personalDistribution esa)

def lines (x : FamilyEducation) : List EstimateLine :=
  let ok := x.accountOK
  let a := x.account
  let m := management false a
  let d := x.donor
  let b := x.tuition.study
  let p := x.personalDistribution
  let k := x.elementaryOrSecondaryUnderStateLaw
  let v := (x.both false).map (·.2)
  let q := (v.map (·.qualifying)).getD 0
  let n := x.tuition.payment.total+p.total
  let c := ((x.tuition.studyCost false).map ExclusionLaw.netSchool).getD 0
  let reduced := !d.nonIndividualContributor
  let mult := if d.joint then 2 else 1
  let correction := m.contributionReturnExemptFromIncrease
  let t := metTest
  let ex := fun e => baseLine (v.isSome && p.exception==e) (Savings.relief false p)
  let moved := x.rollover.map ESAtransfer
  [taxLine ok "Account exempt subject to §511 and §408(e).",t ok,t ok,
   knownDollars (if ok then regularDeposit d else none),t d.cash,t (!d.afterAge18 || d.specialNeeds),
   baseLine ok (2000-d.priorAllDonors),t x.trusteeAcceptable,t x.noLifeInsurance,t x.assetsSeparateOrPooledAsPermitted,
   numbers a.deathOr30BalanceMustBeDistributedAfterAnyExceptions 30,t d.specialNeeds,
   baseLine v.isSome q,baseLine ok x.separateQualifiedHigher,
   baseLine k (x.instructionalAndTuition+x.roomOtherRequiredOrProvidedBySchool+x.computer),
   baseLine ok x.payment529onBehalf ++ taxLine (x.payment529onBehalf>0) "Exempt transfer creates no additional §72 investment.",
   t k,baseLine k x.instructionalAndTuition,baseLine k x.roomOtherRequiredOrProvidedBySchool,
   baseLine k x.computer,baseLine k x.noneducationalGamesInComputer,t k,t (k && x.familySchoolComputer>0),
   t x.donorPriorYearDepositByUnextendedDueDate,
   baseLine reduced (TaxExempt.contributionCap d),baseLine reduced (d.magi-95000*mult),
   baseLine reduced d.magi,baseLine reduced (95000*mult),baseLine reduced (15000*mult),baseLine reduced d.magi,
   knownDollars (v.map (·.taxableEarnings)) ++
      missingEstimate (ok && v.isNone) "Reconcile common expenses, both distributions and prior uses.",
   baseLine (v.isSome && p.total≤q) 0,knownDollars (if p.total>q then v.map (·.exemptEarnings) else none),
   t ok,baseLine ok c,baseLine ok b.assistance25A,baseLine ok b.usedForCredit25A,
   t (n>c),baseLine ok n,baseLine ok c,baseLine v.isSome b.commonCostsToESA,
   taxLine (q>0) "No second deduction, credit or exclusion for this cost.",
   taxLine ok "Apply §529(c) gift, estate and family-transfer rules by analogy.",
   knownDollars (v.map (·.additionalTax)),t (p.exception != .none),ex .death,ex .disability,
   ex .scholarship,ex .academy,ex .solelyCreditAllocation,
   baseLine correction 0,t a.returnedContributionBeforeFirstDayMonthSix,t a.includesAssociatedNetIncome,
   baseLine correction m.attributableEarningsTaxedToContributorInContributionYear,knownDollars (moved.map (·.1)),
   t (moved.any (·.2)),t x.survivorFamilyReceivesAccount,baseLine ok m.deemedDistributed,
   baseLine ok x.military,baseLine ok x.militaryReceivedWithinYear,baseLine ok x.militaryAlreadyToRothOrESA,
   taxLine (x.military>0) "Omit the 12-month frequency restriction.",baseLine ok x.military,
   taxLine ok "Apply the prohibited-transaction and pledge rules of §408(e).",
   taxLine ok "Disregard community property laws.",t m.custodianIsTrustee,t a.report530hRequired]
end FamilyEducation

def splitEducation (chosen : Nat) : FamilyEducation :=
  let y := childCurriculum 2026
  let s : Study529 :=
    {y.study with k:={y.study.k with thisNetCost:=0},institution481:=true,titleIV:=true,
                  advanced:= .requiredTuitionFeesBooksSuppliesEquipment,advancedCost:=20000,
                  assistance25A:=1000,usedForCredit25A:=4000,otherESADistribution:=5000,commonCostsToESA:=chosen}
  { tuition:={y with study:=s},donor:=⟨true,false,false,false,true,220000,0,0⟩,
    account:=⟨true,true,true,false,0,false,false,0⟩,
    personalDistribution:=⟨y.payment.date,5000,1000,.none,0,0⟩ }

theorem separate_account_basis_one_common_cost :
    (splitEducation 0).divided false=some (15000,0) ∧
    (splitEducation 5000).divided false=some (10000,5000) ∧
    (splitEducation 5001).divided false=none ∧
    (((splitEducation 5000).both true).map (fun z => (z.1.taxableEarnings,z.2.taxableEarnings)))=some (2000,0) :=
  by decide +kernel

end TaxLaw.IncomeDeductionsLaw
