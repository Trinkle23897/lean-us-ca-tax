import TaxLaw.KinChecks
import TaxLaw.SourceReading

namespace TaxLaw.PersonalCredit
open TaxCode.Individual Lean SourceReading

-- 2025: distinguish the zero deduction, its nonzero reference
-- value for dependency, and the temporary senior deduction.
def exemptionAllowance : Article "US:151" := ⟨direct (fun _ : Household × Int × B.Facts => true)
  (fun (h,m,f) => (0,5200,B.seniorDeduction h m f))⟩

theorem separate_no_enhanced (h : Household) (m : Int) (f : B.Facts) (sep : h.filing = .mfs) :
    B.seniorDeduction h m f = 0 := by simp [B.seniorDeduction,B.seniorCount,sep]

inductive Reference where | estateOrTrust | nonresidentAlien | maritalStatus
def seeInstead : Reference → String
  | .estateOrTrust => "§642(b)"
  | .nonresidentAlien => "§873(b)(3)"
  | .maritalStatus => "§7703"
def substitute : Article "US:153" := ⟨direct (fun _ => true) seeInstead⟩

structure Contributor where
  support : Nat
  couldOtherwiseClaim : Bool
  writtenWaiver : Bool
  deriving FromJson, ToJson, Repr

-- All support shares include any from the person being supported
-- and all otherwise ineligible people. Each person occurs once.
structure Shares where
  total : Nat
  mine : Nat
  others : List Contributor
  deriving FromJson, ToJson, Repr

def fullSupport (x : Shares) := x.total > 0 && x.mine+(x.others.map (·.support)).sum == x.total
def groupTotal (x : Shares) := x.mine+((x.others.filter (·.couldOtherwiseClaim)).map (·.support)).sum
def otherSafe (s : Nat) (y : Contributor) :=
  2*y.support ≤ s && (!y.couldOtherwiseClaim || 10*y.support ≤ s || y.writtenWaiver)
def multiple (x : Shares) :=
  fullSupport x && 2*x.mine ≤ x.total && 10*x.mine > x.total &&
  2*groupTotal x > x.total && x.others.all (otherSafe x.total)

theorem exactly_ten (x : Shares) (ten : 10*x.mine ≤ x.total) : multiple x = false := by
  simp [multiple,Nat.not_lt.mpr ten]

theorem waivers (x : Shares) (valid : multiple x) (o : Contributor) (other : o ∈ x.others)
    (eligible : o.couldOtherwiseClaim) (substantial : 10*o.support > x.total) :
    o.writtenWaiver = true := by
  simp only [multiple,Bool.and_eq_true,List.all_eq_true] at valid
  have t := valid.2 o other
  simp [otherSafe,eligible,show ¬10*o.support ≤ x.total by omega] at t
  exact t.2

structure Relative where
  dependentFiler : Bool
  filedJointExceptSolelyForRefund : Bool
  nationalityResidenceOrEligibleAdoption : Bool
  listedRelationOrLawfulFullYearHousehold : Bool
  qualifyingChildOfAnyTaxpayer : Bool
  gross : Nat
  shelteredWorkshopDisabledMedicalPurposeAndOperator : Bool
  qualifyingWorkshopGross : Nat
  shares : Shares
  deriving FromJson, ToJson, Repr

def gross152 (x : Relative) :=
  if x.shelteredWorkshopDisabledMedicalPurposeAndOperator then x.gross - x.qualifyingWorkshopGross else x.gross
def qr (x : Relative) :=
  !x.dependentFiler && !x.filedJointExceptSolelyForRefund &&
    x.nationalityResidenceOrEligibleAdoption && x.listedRelationOrLawfulFullYearHousehold &&
    !x.qualifyingChildOfAnyTaxpayer && gross152 x < 5200 &&
    fullSupport x.shares && (2*x.shares.mine > x.shares.total || multiple x.shares)

structure MissingChild where
  nonFamilyKidnappingPresumedByAuthorities : Bool
  yearEndsWhileMissing : Bool
  yearBegin : Nat
  yearTurns18 : Nat
  deathDeterminationYear : Option Nat
  priorDays : Nat
  togetherBefore : Nat
  wasRelativeBefore : Bool

def protectedChild (x : MissingChild) :=
  x.nonFamilyKidnappingPresumedByAuthorities && x.yearEndsWhileMissing &&
    x.yearBegin ≤ x.yearTurns18 && !x.deathDeterminationYear.any (· < x.yearBegin)

inductive DependencyQuery where
  | ordinary (facts : Kin.HouseholdFacts) (h : Household) (c : California.Facts)
  | relative (s : Relative)
  | missing (m : MissingChild)
  | scholarship (studentChild : Bool) (supportIncluded qualifiedScholarship : Nat)
  | oldRelease (separatedParentsSupportCustodySatisfied qualifyingPre1985Instrument msa : Bool)
      (noncustodialPaid : Nat)

inductive DependencyAnswer where
  | verified (qualifications : Option (List Kin.Qualifications))
  | qualifies (yes : Bool)
  | deemedAbode151_24_2_32AndRelative (abode relative : Bool)
  | countedSupport (n : Nat)
  | noncustodialTest (yes : Bool)

def determine : DependencyQuery → DependencyAnswer
  | .ordinary k h c => .verified ((Kin.verified k h c).toOption.map (fun (_,_,qs) => qs))
  | .relative s => .qualifies (qr s)
  | .missing m => .deemedAbode151_24_2_32AndRelative
      (protectedChild m && 2*m.togetherBefore > m.priorDays) (protectedChild m && m.wasRelativeBefore)
  | .scholarship yes support paid => .countedSupport (if yes then support-paid else support)
  | .oldRelease a b c amount => .noncustodialTest (a && b && !c && amount ≥ 600)

def dependents : Article "US:152" := ⟨direct (fun _ => true) determine⟩
def sameDefinition : Article "CA:17056" :=
  ⟨direct (fun x : Bool × DependencyQuery => x.1) (fun x => determine x.2)⟩

-- Only a relative other than a qualifying child. Do not fabricate a
-- majority support payment to satisfy the ordinary Kin input rules or
-- switch the filer to HOH when dependent treatment rests solely on §152(d)(3).
structure ParentClaim where
  singleWages : Nat
  qualifyingRelative : Relative
  verifiedAdultParentsAndTimelyIdentifiersNoSeparateStatusCreditOrElection : Bool
  deriving FromJson, ToJson, Repr

structure ParentReturn where
  multipleSupport : Bool
  claimable : Bool
  qualifiesForHOHByAgreement : Bool
  owner : Personal.Output
  deriving ToJson, Repr

def claimParent (q : ParentClaim) : Except String ParentReturn := do
  let x := q.qualifyingRelative
  if !q.verifiedAdultParentsAndTimelyIdentifiersNoSeparateStatusCreditOrElection ||
      !fullSupport x.shares || x.qualifyingWorkshopGross > x.gross ||
      x.dependentFiler || x.qualifyingChildOfAnyTaxpayer then
    throw "Verify all shares, ordinary unmarried US adult parent, tax identification, both legal definitions and no independent HOH basis"
  let yes := qr x
  let h : Household := {filing := .single,head := ⟨35,false⟩,wages := q.singleWages,
                         dependents := if yes then [{ age := 70,monthsWithTaxpayer := 0 }] else []}
  let r ← Personal.calculate {base := {California.Examples.owner with household := h}}
  return ⟨multiple x.shares,yes,false,r⟩

def familyShares (paid : Nat) : ParentClaim :=
  let shares : Shares := ⟨10000,paid,[⟨4500,true,true⟩,⟨5500-paid,true,true⟩]⟩
  ⟨100000,⟨false,false,true,true,false,0,false,0,shares⟩,true⟩

set_option maxRecDepth 100000 in
theorem agreement_changes_tax :
    (claimParent (familyShares 1000)).toOption.map (fun q => q.owner.netTax) = some 18511 ∧
    (claimParent (familyShares 1001)).toOption.map (fun q => q.owner.netTax) = some 17536 := by decide +kernel

end TaxLaw.PersonalCredit
