import TaxLaw.SupplementFunds
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open Supp (District Allocations Administrative Survey)
deriving instance Repr, ToJson, FromJson for District, Allocations, Survey, Administrative

inductive LevyFunds where
  | reserve (facts : Administrative)
  | firstGrant (fiscalStart : Nat) (claimSubmitted : Date) (bothCertify approved : Bool)
               (prudentAndEssentialCents alreadyAllocatedCents : Nat)
  | aid (within7565 : Bool)
  | allocate (facts : Allocations)
  | specialDistrict (supplement allocatedToDistrict countySupervisorsGovern : Bool)
  | charges (ariseFromSupplementalDelinquency : Bool)
  | commenced (actOn : Date) (changedOrCompleted : Bool)
  deriving Repr, ToJson, FromJson

abbrev Shares := List (Nat × Nat)

inductive Destination where
  | outside
  | reserveFirstSolelyForAdmin (cents : Nat)
  | historicalFund (appropriationDollars claimCents : Nat) (guidance refer pay : Date)
  | withinInitialGrantOnly
  | noFurtherAppropriationIntendedOrReimbursementRequired
  | pay (redevelopment : Nat) (localEntities schools : Shares) (specificFunds : List Nat)
        (ordinaryDeadline : Date) (biannualAllowed : Bool) (estimatesDue : Date × Date)
  | disburseDirectWithout98_6
  | part8From4651
  | withinChapterDates
  deriving Repr, ToJson, DecidableEq

def revenueRule : String → LevyFunds → Option (Resolution Destination)
  | "75.60", .reserve f =>
      some (.onlyWhen true .outside (.reserveFirstSolelyForAdmin (Supp.allowance f)))
  | "75.65", .firstGrant yr d both yes costs prior => do
      guard d.valid
      return .onlyWhen (yr==1983 && d.stamp≤19840115 && both && yes && costs>prior)
        .outside (.historicalFund 10075490 (costs-prior) ⟨1983,12,1⟩ ⟨1984,3,1⟩ ⟨1984,4,15⟩)
  | "75.66", .aid first =>
      some ⟨true,first,.outside,.noFurtherAppropriationIntendedOrReimbursementRequired,.withinInitialGrantOnly⟩
  | "75.70", .allocate a => do
      guard (a.periodClose.valid && a.fiscalStart≥1985 && a.fiscalStart==Supp.fiscal a.periodClose)
      let (gov,districts) ← Supp.allocation a
      let estimates := (Date.mk a.fiscalStart 11 15, Date.mk (a.fiscalStart+1) 4 15)
      return .onlyWhen true .outside (.pay a.hsc33670 gov districts a.debtLeviesByFund
          (California.Statute.plusDays 30 a.periodClose) (a.population≤500000) estimates)
  | "75.71", .specialDistrict under special governed =>
      some ⟨under&&special,governed,.outside,.disburseDirectWithout98_6,.outside⟩
  | "75.72", .charges late => some (.onlyWhen late .outside .part8From4651)
  | "75.80", .commenced d changed => do
      guard d.valid
      return .onlyWhen (changed && d.stamp≥19830701) .outside .withinChapterDates
  | _,_ => none

theorem allocation_cap (f : Administrative) :
    let r := Supp.allowance f
    20*r ≤ f.chapterReceiptsSince1987Cents ∧ r ≤ f.directAndAllowedA87Cents :=
  (Supp.both_limits f).symm

theorem excluded_school (u : District) (h : u.multicountyNotControl ∨ u.priorExcessTaxSchool) :
   Supp.counted u = 0 := by simp [Supp.counted,h]

theorem independent_only (chapter district county : Bool) :
   resolve (revenueRule "75.71") (.specialDistrict chapter district county) =
       some .disburseDirectWithout98_6 ↔ chapter ∧ district ∧ county=false := by
  cases chapter <;> cases district <;> cases county <;> decide

def sampleSurvey (diff : Nat) : LevyFunds :=
  .reserve ⟨⟨2025,100,95,diff,1000⟩,true,true,60000,1000000⟩

def distro (pop : Nat) (excess : Bool) : LevyFunds :=
  .allocate ⟨2025,pop,⟨2025,12,31⟩,51000,1000,10,[2,3],[⟨200,false,excess⟩],[500]⟩

theorem error_threshold :
    resolve (revenueRule "75.60") (sampleSurvey 75) = some (.reserveFirstSolelyForAdmin 50000) ∧
    resolve (revenueRule "75.60") (sampleSurvey 76) = some (.reserveFirstSolelyForAdmin 0) :=
    by decide +kernel

theorem allocates_to_fund (k : String) (x : LevyFunds) (v : Destination) :
    resolve (revenueRule k) x=some v ↔ permits (revenueRule k) x v :=
  prescribed_effect (revenueRule k) x v
end TaxLaw.RealEstateLaw
