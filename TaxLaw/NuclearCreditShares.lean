import TaxLaw.VerifiedHydrogen

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive PublicOwner where
  | government | mutualOrCooperative | ruralLoanUtility | privateOwner
  deriving Repr, DecidableEq, ToJson, FromJson
inductive ProjectPartner where
  | constructionOrDesign | steam | fuel | lender | equityOwner | partnershipMember | none
  deriving Repr, DecidableEq, ToJson, FromJson

structure NuclearProduction where
  yearBegins : Date
  service : Date
  domesticOwnershipAndNuclearGeneration : Bool
  designApproval : Date
  comparablePre1994Approval : Bool
  awardedUnutilizedCapacity : Bool
  pre2021CapacityUsedNationally : Nat
  allocatedMW : Nat
  attributableNameplateMW : Nat
  excessOverIndexedReferenceMills : Nat
  datedKwhSoldToUnrelatedDuringYear : List (Date × Nat)
  verifiedCleanHydrogenUseKwh : Nat
  annualSalesServiceAndProductReceipts : Nat
  zeroEmissionProgramPayments : Nat
  fullCreditReducesProgramPayments : Bool
  specifiedForeign : Bool
  foreignInfluencedSpecialTest : Bool
  labor : LaborCompliance
  publicOwner : PublicOwner
  partnershipLevel : Bool
  ownerShareBps : Nat
  electedPartner : ProjectPartner
  partnerElectionAmount : Nat
  allSalesIn2025AllocationAndReceiptsConfirmed : Bool
  deriving Repr, ToJson, FromJson

def advancedDesign (x : NuclearProduction) :=
  x.designApproval.valid && x.designApproval.stamp > 19931231 && !x.comparablePre1994Approval
def advancedUnit (x : NuclearProduction) :=
  x.domesticOwnershipAndNuclearGeneration && advancedDesign x &&
    (x.awardedUnutilizedCapacity || (x.service.stamp > 20050808 && x.service.year ≤ 2020))
def nuclearKnown (x : NuclearProduction) :=
  x.allSalesIn2025AllocationAndReceiptsConfirmed && x.yearBegins.valid && x.yearBegins.year == 2025 &&
    x.service.valid && x.designApproval.valid && x.designApproval.stamp ≤ x.service.stamp &&
    (ISO.afterMonths x.service 96).valid && x.ownerShareBps ≤ 10000 &&
    x.datedKwhSoldToUnrelatedDuringYear.all (fun p =>
      p.1.valid && x.service.stamp ≤ p.1.stamp && p.1.year ≤ 2025)
def energyKwh (x : NuclearProduction) :=
  if advancedUnit x then
    (x.datedKwhSoldToUnrelatedDuringYear.map (fun p =>
      if creditPeriodContains x.service 8 p.1 then p.2 else 0)).sum
  else (x.datedKwhSoldToUnrelatedDuringYear.map Prod.snd).sum+x.verifiedCleanHydrogenUseKwh
def reactor (x : NuclearProduction) :=
  Production.Nuclear.mk (advancedUnit x) x.domesticOwnershipAndNuclearGeneration (energyKwh x)
    x.allocatedMW x.attributableNameplateMW x.excessOverIndexedReferenceMills
    (x.annualSalesServiceAndProductReceipts+if x.fullCreditReducesProgramPayments then 0 else x.zeroEmissionProgramPayments)
    (repairMet x.labor)
def capacityMet (x : NuclearProduction) :=
  x.allocatedMW > 0 && x.allocatedMW ≤ min 6000 x.attributableNameplateMW &&
    (!x.awardedUnutilizedCapacity || x.allocatedMW + x.pre2021CapacityUsedNationally ≤ 6000)
def nuclearJ (x : NuclearProduction) :=
  if nuclearKnown x && advancedUnit x && capacityMet x then Production.advancedPrice (reactor x) else 0
def barred45U (x : NuclearProduction) :=
  (x.specifiedForeign && x.yearBegins.stamp > 20250704) ||
    (x.foreignInfluencedSpecialTest && x.yearBegins.stamp > 20270704)
def legacyUnit (x : NuclearProduction) :=
  !advancedUnit x && x.domesticOwnershipAndNuclearGeneration && x.service.stamp < 20220816
def nuclearU (x : NuclearProduction) :=
  if nuclearKnown x && legacyUnit x && !barred45U x then Production.emissionFree (reactor x) else 0

theorem no_double_nuclear_production (x : NuclearProduction) :
    nuclearJ x = 0 ∨ nuclearU x = 0 := by
  cases h : advancedUnit x
  · left; simp [nuclearJ,h]
  · right; simp [nuclearU,legacyUnit,h]

def publicShare (x : NuclearProduction) :=
  if x.partnershipLevel then DRD.ratio x.ownerShareBps 10000 (nuclearJ x) else nuclearJ x
def eligiblePartner (x : NuclearProduction) :=
  match x.electedPartner with
  | .partnershipMember => x.partnershipLevel
  | .none => false
  | _ => true
def publicAssignment (x : NuclearProduction) :=
  if x.publicOwner != .privateOwner && eligiblePartner x && x.partnerElectionAmount ≤ publicShare x
    then x.partnerElectionAmount else 0

theorem no_excess_assignment (x : NuclearProduction) : publicAssignment x ≤ publicShare x := by
  unfold publicAssignment
  split <;> simp_all

def advancedRows (x : NuclearProduction) : CreditRows :=
  let k := nuclearKnown x
  let u := advancedUnit x
  let a := k && u && capacityMet x
  let r := x.awardedUnutilizedCapacity
  let publicEntity := x.publicOwner != .privateOwner
  let partner := fun (e : ProjectPartner) => x.electedPartner == e
  let t := publicAssignment x
  let election := decide (t > 0)
  let kw := energyKwh x
  [[money k (nuclearJ x),requireReview (!k) "Confirm attributable sales, nameplate, capacity award, dates and reference-price excess."],
   [fractional a 18 1000],
   [countWhen a kw],
   [clause a False (.date x.service),note a "Eight years from original service date."],
   [countWhen a kw,note a "Sold to an unrelated ultimate buyer this year."],
   [fractional a (kw*18*x.allocatedMW) (1000*x.attributableNameplateMW)],
   [countWhen a x.allocatedMW],
   [countWhen a x.attributableNameplateMW],
   [countWhen k 6000],
   [note a "Treasury capacity allocation."],
   [note a "Treasury prescribes application procedures within six months."],
   [note r "Reallocate unutilized capacity after 2020."],
   [note (r && x.service.year ≤ 2020) "First preference for previously placed facilities."],
   [note (r && x.service.year > 2020) "Then allocate in service-date order."],
   [countWhen r (6000-x.pre2021CapacityUsedNationally)],
   [countWhen r 6000],
   [countWhen r x.pre2021CapacityUsedNationally],
   [note r "Special residual allocation."],
   [countWhen r x.allocatedMW],
   [note r "Waive §45J(d)(1)(B) service-date restriction."],
   [money a (125000*x.allocatedMW)],
   [countWhen a x.allocatedMW],
   [countWhen a 1000],
   [money a (nuclearJ x)],
   [fractional a x.excessOverIndexedReferenceMills 1000],
   [fractional a 3 100],
   [note a "Index eight cents for year of sale, rounded to nearest mill."],
   [note k "Apply the facility and design tests."],
   [note u "Advanced nuclear power facility."],
   [note x.domesticOwnershipAndNuclearGeneration "Taxpayer-owned nuclear production."],
   [clause (k && !r) (!(x.service.stamp > 20050808 && x.service.year ≤ 2020)) (.date x.service)],
   [clause (advancedDesign x) False (.date x.designApproval)],
   [money election t],
   [money publicEntity (publicShare x)],
   [money election t,requireReview (x.partnerElectionAmount > 0 && !election) "Verify public entity, eligible partner and size of election."],
   [money election t,money election (publicShare x-t),note election "Partner amount first, residual public-owner amount second."],
   [note election "Public owner and project partner definitions."],
   [note publicEntity "Qualified public entity."],
   [note (x.publicOwner == .government) "Government, subdivision, agency or instrumentality."],
   [note (x.publicOwner == .mutualOrCooperative) "Qualifying mutual or cooperative electric company."],
   [note (x.publicOwner == .ruralLoanUtility) "Nonprofit utility with qualifying rural electrification loan or guarantee."],
   [note (eligiblePartner x) "Eligible project partner."],
   [note (partner .constructionOrDesign) "Design or construction participant."],
   [note (partner .steam) "Nuclear steam system supplier."],
   [note (partner .fuel) "Fuel supplier."],
   [note (partner .lender) "Financial institution financing construction or operation."],
   [note (partner .equityOwner) "Facility owner."],
   [note x.partnershipLevel "Partnership determined credit."],
   [money (x.partnershipLevel && publicEntity) (publicShare x)],
   [note (x.partnershipLevel && partner .partnershipMember) "Partner eligible."],
   [note election "Partner uses first tax year ending with or after public entity's credit year."],
   [note election "Disregard benefit for §141(b)(1) private business use."],
   [note a "Apply §45(e)(1), (3)-(5) geography, ownership, related-sale and allocation rules."]]

def legacyRows (x : NuclearProduction) : CreditRows :=
  let k := nuclearKnown x
  let p := reactor x
  let a := k && legacyUnit x && !barred45U x
  let base := 3*p.kwh
  let excess := 1000*p.grossAfterSpecialRules-26*p.kwh
  let reduction := min (100*base) (16*excess)
  [[money k (nuclearU x),requireReview (!k) "Confirm qualifying 2025 sales, electricity receipts and program amounts.",
    requireReview (!x.labor.recordsRatesAllContractorsAndReliefConfirmed) "Verify wages before increasing the credit."],
   [fractional a base 1000],
   [fractional a 3 1000],
   [countWhen a p.kwh],
   [countWhen a p.kwh,note a "Own production."],
   [countWhen a (p.kwh-x.verifiedCleanHydrogenUseKwh)],
   [fractional a reduction 100000],
   [note (legacyUnit x) "Qualified nuclear power facility."],
   [note x.domesticOwnershipAndNuclearGeneration "Taxpayer-owned nuclear generation."],
   [money (advancedUnit x) 0],
   [clause k (x.service.stamp ≥ 20220816) (.date x.service)],
   [fractional a reduction 100000],
   [fractional a base 1000],
   [fractional a (16*excess) 100000],
   [money a p.grossAfterSpecialRules],
   [fractional a (26*p.kwh) 1000],
   [fractional a 26 1000],
   [countWhen a p.kwh],
   [clause a x.fullCreditReducesProgramPayments (.dollars x.zeroEmissionProgramPayments)],
   [note (x.zeroEmissionProgramPayments > 0) "Government zero-emission payment program."],
   [note x.fullCreditReducesProgramPayments "Exclude receipts because full computed credit reduces program payments."],
   [note a "Energy from conversion of nuclear fuel."],
   [note a "2025 indexed amounts rounded to mills."],
   [countWhen a x.verifiedCleanHydrogenUseKwh, note a "Verified hydrogen use deemed sold. Apply remaining §45(e) special rules."],
   [money (x.specifiedForeign && x.yearBegins.stamp > 20250704) 0],
   [money (x.foreignInfluencedSpecialTest && x.yearBegins.stamp > 20270704) 0],
   [countWhen (a && p.prevailing) 5],
   [note (a && p.prevailing) "Local prevailing wages for alterations and repairs, including subcontractors."],
   [money a (x.labor.repairInApplicablePeriod.map workerPenalty).sum],
   [note a "Treasury wage and verification rules."],
   [money (x.yearBegins.year > 2032) 0]]

def reallocatedUnit (reallocated : Bool) : NuclearProduction :=
  ⟨⟨2025,1,1⟩,⟨2021,4,1⟩,true,⟨2001,8,1⟩,false,reallocated,5000,400,800,0,
   [(⟨2025,11,1⟩,1000000)],0,30000,1000,true,true,false,recordedWork 180,
   .government,true,2000,.partnershipMember,1200,true⟩
theorem nuclear_paths_and_foreign_date :
    nuclearJ (reallocatedUnit true) = 9000 ∧ publicAssignment (reallocatedUnit true) = 1200 ∧
    nuclearU (reallocatedUnit false) = 11800 ∧
    nuclearU {(reallocatedUnit false) with yearBegins := ⟨2025,7,4⟩} = 11800 ∧
    nuclearU {(reallocatedUnit false) with yearBegins := ⟨2025,7,5⟩} = 0 := by decide +kernel

inductive QualifiedPower where
  | advancedNuclear (facts : NuclearProduction)
  | zeroEmissionPower (facts : NuclearProduction)
  | hydrogenMade (facts : CleanHydrogen)
  deriving Repr, ToJson, FromJson

def powerClaimsPlan : QualifiedPower → Plan CreditEffect
  | .advancedNuclear x => ⟨"US:45J",advancedRows x⟩
  | .zeroEmissionPower x => ⟨"US:45U",legacyRows x⟩
  | .hydrogenMade x => ⟨"US:45V",hydrogenRows x⟩
abbrev powerClaimsRule := readPlan powerClaimsPlan
theorem powerClaims_cases (k : String) (x : QualifiedPower) (v : Judgments CreditEffect) :
    resolve (powerClaimsRule k) x = some v ↔ permits (powerClaimsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
