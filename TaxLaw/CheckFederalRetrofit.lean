import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalRetrofitLimits

namespace TaxLaw.CheckFederalRetrofit
open Lean StatutoryCheck

open CheckFederalEnergyCosts CheckFederalEnergyProofs CheckFederalHomeEquipment CheckFederalRetrofitLimits

structure Site where
  home : Dwelling
  jointOccupantsFilingSeparately : Bool
  work : List Entry
  deriving Repr,ToJson,FromJson

structure Claim where
  individual : Bool
  period : Sequence
  personalSites : List Site
  jointSpouseSites : List Site
  livedApartInDistinctMainHomes : Bool
  section26LimitCents : Nat
  priorCreditsCents : Nat
  deriving Repr,ToJson,FromJson

def sufficient (h : Site) :=
  !residential h.home || !h.home.existing || h.work.all (fun e =>
    (e.asset.placedInService.valid && e.asset.placedInService.year > 2025) ||
      (reliableEntry e && (h.jointOccupantsFilingSeparately ||
        (e.asset.otherOccupantsOutlaysCents == 0 && e.panel.all (fun p => p.asset.otherOccupantsOutlaysCents == 0)))))

def complete (x : Claim) :=
  x.period.tax.valid && x.period.priorFirst.valid && x.period.priorFirst.stamp < x.period.tax.first.stamp &&
    (x.personalSites ++ x.jointSpouseSites).all sufficient

def ownsMain (s : Site) := s.home.owned && s.home.use == .principal121

def individualLimits (x : Claim) :=
  x.livedApartInDistinctMainHomes && x.personalSites.any ownsMain && x.jointSpouseSites.any ownsMain

-- Published 2025 Form 5695 lines 22d, 23d, 24d and 25e display
-- category ceilings. The instructions for 24a add a condition on oil.
-- Line 25b has codes for windows and equipment, but not doors or
-- insulation. Compare the resulting limits with the statutory rules.
def printedItems (e : Entry) (available : List Charge) :=
  match e.kind with
  | .furnaceOrBoiler .oil tier r => if tier && blend r then available else []
  | .barrier .. | .exteriorDoor .. => available.filter (fun q => q.kind != Line.panel)
  | _ => available

def charges (form : Bool) (p : Sequence) (s : Site) :=
  s.work.flatMap fun e =>
    let items := qualify p s.home e
    if form then printedItems e items else items

noncomputable def expenses (form : Bool) (p : Sequence) (s : Site) :=
  s.work.flatMap fun e =>
    if form then printedItems e (purchases p s.home e) else purchases p s.home e

theorem expenses_at_each_site (f : Bool) (p : Sequence) (s : Site) :
    charges f p s = expenses f p s := by
  simp only [charges,expenses,eligibility_exact]

def annualAmount (form : Bool) (x : Claim) :=
  let a := x.personalSites.flatMap (charges form x.period)
  let b := x.jointSpouseSites.flatMap (charges form x.period)
  if individualLimits x then total form a + total form b else total form (a ++ b)

noncomputable def eligibleAmount (f : Bool) (x : Claim) : Rat := by
  classical
  let subtotal := fun (s : List Site) => capped f (s.flatMap (expenses f x.period))
  exact if (∃ a ∈ x.personalSites, ownsMain a) ∧ (∃ b ∈ x.jointSpouseSites, ownsMain b) ∧
    x.livedApartInDistinctMainHomes then subtotal x.personalSites + subtotal x.jointSpouseSites
  else subtotal (x.personalSites ++ x.jointSpouseSites)

theorem home_limits (f : Bool) (x : Claim) : annualAmount f x = eligibleAmount f x := by
  have t := funext (expenses_at_each_site f x.period)
  simp only [annualAmount,eligibleAmount,individualLimits,annual_limits,t,List.flatMap_append,
    Bool.and_eq_true,List.any_eq_true,and_comm,and_assoc,and_left_comm]

structure Balance where
  generatedCents : Money
  allowedCents : Money
  lostToTaxLimitCents : Money
  reduceAnyPropertyBasisIncreaseByAllowedCredit : Bool
  attachJointOccupancyAllocation : Bool
  combineTwoSpouseForms : Bool
  deriving Repr,DecidableEq,ToJson

def allocationForm (x : Claim) :=
  (x.personalSites ++ x.jointSpouseSites).any
    (fun s => s.jointOccupantsFilingSeparately && (charges false x.period s).any (fun q => 0 < q.personal))

def need := "核对住宅、税年、投用日期、厂商登记、设备或成本证明。"

def differing (a b : Rat) :=
  s!"§25C 与 2025 Form 5695 的填表额不同。法条可抵 {a.num}/{a.den} 美分，按表可抵 {b.num}/{b.den} 美分。需要核对单项上限、燃油炉评级或配电设备所服务的项目。"

def settle (x : Claim) (a b : Rat) : Outcome Balance :=
  let room := cents (x.section26LimitCents - x.priorCreditsCents)
  let actual := min a room
  let other := min b room
  if actual ≠ other then .needs (differing actual other)
  else .ordinary ⟨cash a,cash actual,cash (a-actual),decide (0 < actual),allocationForm x,individualLimits x⟩

def allocation (x : Claim) (a b : Rat) (y : Outcome Balance) : Prop :=
  let capacity := cents (x.section26LimitCents - x.priorCreditsCents)
  let unpaid := max 0 (a - capacity)
  let printed := min capacity b
  (a - unpaid ≠ printed ∧ y = .needs (differing (a-unpaid) printed)) ∨
  (a - unpaid = printed ∧ y = .ordinary ⟨cash a,cash printed,cash unpaid,
    decide (0 < printed),allocationForm x,individualLimits x⟩)

theorem tax_limit (x : Claim) (a b : Rat) (y : Outcome Balance) :
    settle x a b = y ↔ allocation x a b y := by
  have h (m n : Rat) : max 0 (m - n) = m - min m n := by grind
  have j (m n : Rat) : m-(m-n) = n := by grind
  have k (m n : Rat) : min m n = min n m := by grind
  simp only [settle,allocation,h,j,k]
  grind

-- A shared residence has its own group of payers. If pooling
-- different dwellings changes the result, obtain the breakdown.
def interactingSites (p : Sequence) (xs : List Site) :=
  let entries := xs.map (charges false p)
  1 < (entries.filter (!·.isEmpty)).length &&
    entries.flatten.any (fun c => 0 < c.otherResidents) &&
    total false entries.flatten != (entries.map (total false)).sum

def missingAllocation (x : Claim) :=
  if individualLimits x then interactingSites x.period x.personalSites ||
    interactingSites x.period x.jointSpouseSites
  else interactingSites x.period (x.personalSites ++ x.jointSpouseSites)

def sitesNeed := "多处住宅与其他申报人共付，年度上限相互影响。需要按各处住所核对额度分摊。"

def run (x : Claim) : Outcome Balance :=
  if !x.individual then .outside
  else if !complete x then .needs need
  else if missingAllocation x then .needs sitesNeed
  else settle x (annualAmount false x) (annualAmount true x)

def law (x : Claim) (y : Outcome Balance) : Prop :=
  (¬x.individual ∧ y = .outside) ∨
  (x.individual ∧ ((complete x ∧
      ((missingAllocation x ∧ y = .needs sitesNeed) ∨
        (¬missingAllocation x ∧ allocation x (eligibleAmount false x) (eligibleAmount true x) y))) ∨
    (¬complete x ∧ y = .needs need)))

theorem agrees (x : Claim) (y : Outcome Balance) : run x = y ↔ law x y := by
  simp only [run,law,←home_limits,←tax_limit]
  grind

def article (price : Nat) : Asset :=
  ⟨⟨2025,9,1⟩,none,⟨2025,9,1⟩,true,72,some exampleID,amount price,[],0⟩

def equipment : Site :=
  let furnace := {article 580000 with costsCents := {amount 580000 with onsiteOriginal := 190000}}
  let receptacle : Panel := ⟨article 320000,true,200,true,false⟩
  let roof := {article 120000 with
    costsCents := {amount 120000 with onsiteOriginal := 220000}, serial := none}
  ⟨mainHome,false,[⟨.heatPump false true true,furnace,some receptacle⟩,⟨.barrier true true,roof,none⟩]⟩

def build : Claim := ⟨true,annual,[equipment],[],false,300000,50000⟩

theorem financed_amount_and_envelope_labor :
    run build = .ordinary ⟨⟨296000,1⟩,⟨250000,1⟩,⟨46000,1⟩,true,false,false⟩ ∧
    cash (charge {article 120000 with
      financing := [⟨20000,true,true⟩], costsCents := {amount 120000 with onsiteOriginal := 150000}}
      .door).personal = ⟨100000,1⟩ := by decide +kernel

def crossYear (safeHarbor : Bool) : Entry :=
  let panel := {article 320000 with
    placedInService := ⟨2024,12,27⟩, completedOrAuditPaid := ⟨2024,12,27⟩, serial := none}
  ⟨.heatPump true true true,article 480000,some ⟨panel,true,200,true,safeHarbor⟩⟩

theorem prior_installation_and_later_election :
    cash (total false (qualify annual mainHome (crossYear true))) = ⟨204000,1⟩ ∧
    cash (total false (qualify annual mainHome (crossYear false))) = ⟨144000,1⟩ ∧
    cash (total false (qualify annual mainHome
      {(crossYear true) with asset := {article 480000 with serial := none}})) = ⟨0,1⟩ := by
  decide +kernel

def separateHomes (apart : Bool) : Claim :=
  let walls : Site := ⟨mainHome,false,[⟨.barrier true true,{article 400000 with serial := none},none⟩]⟩
  let glazing : Site := ⟨mainHome,false,[⟨.window true,article 400000,none⟩]⟩
  ⟨true,annual,[walls],[glazing],apart,1000000,0⟩

theorem separate_main_home_allowances :
    cash (annualAmount false (separateHomes true)) = ⟨180000,1⟩ ∧
    cash (annualAmount false (separateHomes false)) = ⟨120000,1⟩ := by decide +kernel

def auditOnly (recordKept : Bool) : Entry :=
  let facts := Audit.mk true true true true true true true recordKept true
  ⟨.audit facts,{article 65000 with serial := none},none⟩

theorem rental_audit_and_owner_requirement :
    let h := {mainHome with owned := false}
    cash (total false (qualify annual h (auditOnly true))) = ⟨15000,1⟩ ∧
    qualify annual h (auditOnly false) = [] ∧
    qualify annual h ⟨.window true,article 280000,none⟩ = [] := by decide +kernel

theorem oil_blend_boundary :
    performance (.furnaceOrBoiler .oil false ⟨true,14,3,3,100⟩) = true ∧
    performance (.furnaceOrBoiler .oil false ⟨true,14,3,2,100⟩) = false ∧
    performance (.furnaceOrBoiler .propane false ⟨true,14,3,3,100⟩) = false := by decide +kernel

end TaxLaw.CheckFederalRetrofit
