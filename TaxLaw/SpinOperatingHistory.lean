import TaxLaw.SpinInvestmentAssets

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)

-- Each candidate line is traced through the separate affiliated group.
-- Control acquisitions include indirect acquisitions by distributing
-- and all distributee corporations, grouped as §355(b)(2)(D) requires.
structure BusinessLine355 where
  operatingAfter : Bool
  activeContinuouslySince : Date
  latestTaxableBusinessPurchase : Option Date := none
  taxableGroupEntryWhileOperating : Option Date := none
  acquisitionsOfControl : List (Date × Bool) := []
  inAffiliatedMember : Bool := false
  deriving Repr, FromJson, ToJson
def sufficientYears (day origin : Date) (years : Nat) :=
  origin.valid && (anniversaryBefore day years).valid && origin.stamp ≤ (anniversaryBefore day years).stamp
def validLine (day : Date) (b : BusinessLine355) :=
  let before := fun (d : Date) => d.valid && d.stamp ≤ day.stamp
  before b.activeContinuouslySince && b.latestTaxableBusinessPurchase.all before &&
    b.taxableGroupEntryWhileOperating.all before && b.acquisitionsOfControl.all (before ·.1)
def taxableBusiness (day : Date) (b : BusinessLine355) :=
  b.latestTaxableBusinessPurchase.any (insideFive day) || b.taxableGroupEntryWhileOperating.any (insideFive day)
def recentControl (day : Date) (b : BusinessLine355) :=
  b.acquisitionsOfControl.filter (fun a => insideFive day a.1)
def activeLine (day : Date) (b : BusinessLine355) :=
  b.operatingAfter && sufficientYears day b.activeContinuouslySince 5 && !taxableBusiness day b &&
    !(recentControl day b).any Prod.snd
def activeGroup (day : Date) (lines : List BusinessLine355) := lines.any (activeLine day)
def ordinaryBusiness : BusinessLine355 := ⟨true,⟨2020,6,1⟩,none,none,[],false⟩
theorem separate_group_entry :
    activeLine spinDay ordinaryBusiness ∧
    ¬activeLine spinDay {ordinaryBusiness with taxableGroupEntryWhileOperating := some ⟨2020,6,2⟩} ∧
    activeLine spinDay {ordinaryBusiness with acquisitionsOfControl := [(⟨2024,1,2⟩,false)]} ∧
    ¬activeLine spinDay {ordinaryBusiness with acquisitionsOfControl := [(⟨2024,1,2⟩,true)]} :=
  by decide +kernel

def activityRows355 (day : Date) (retained : List BusinessLine355)
    (distributed : List (List BusinessLine355)) (onlyControlled valid : Bool) : List Finding :=
  let both := valid && !distributed.isEmpty && distributed.all (activeGroup day)
  let trading := both && activeGroup day retained
  let pure := both && onlyControlled
  let allLines := retained ++ distributed.flatten
  let any := fun (f : BusinessLine355 → Bool) => instructionIf (valid && allLines.any f)
  [instructionIf (trading || pure) "Every required group satisfies the active business test.",
   instructionIf trading "Both distributing and every controlled issuer actively operate immediately afterwards.",
   instructionIf pure "Distributing held only the controlled interests and every controlled issuer is active.",
   any (activeLine day) "One or more lines pass all requirements.",
   any (·.operatingAfter) "Conducted immediately after distribution.",
   any (fun t => sufficientYears day t.activeContinuouslySince 5) "Active throughout five years.",
   any (fun t => !taxableBusiness day t) "No taxable acquisition of this business during those years.",
   any (fun t => !(recentControl day t).any Prod.snd) "No disqualifying control acquisition.",
   any (fun t => (recentControl day t).isEmpty) "No recent control acquisition.",
   any (fun t => !(recentControl day t).isEmpty && !(recentControl day t).any Prod.snd)
     "Each recent control acquisition was a nonrecognition transaction.",
   instructionIf valid "Combine affiliated distributee corporations, disregarding §1504(b).",
   any (·.inAffiliatedMember) "Take the affiliate's activity into account.",
   instructionIf valid "Use each corporation as common parent of its separate group.",
   any (fun t => t.taxableGroupEntryWhileOperating.any (insideFive day)) "Taxable entry is a taxable business acquisition.",
   instructionIf valid "Apply the group regulations to history, stock acquisitions and control."]

structure SubsidiaryHistory where
  taxableREITSubsidiarySince : Date
  continuousControlSince : Date
  minimumPowerDuringPeriod : ControlSnapshot
  intermediatePartnershipProfitAndCapitalBP : List (Nat × Nat) := []
  deriving Repr, FromJson, ToJson
def powerValid (s : ControlSnapshot) :=
  s.combinedVotesBP ≤ 10000 && s.countsByNonvotingClassBP.all (· ≤ 10000)
def controlsSnapshot (s : ControlSnapshot) :=
  powerValid s && Reorg.controls s.combinedVotesBP s.countsByNonvotingClassBP
def controlHistory (d : Date) (s : SubsidiaryHistory) :=
  sufficientYears d s.continuousControlSince 3 && controlsSnapshot s.minimumPowerDuringPeriod &&
    s.intermediatePartnershipProfitAndCapitalBP.all
      (fun q => 8000 ≤ min q.1 q.2 && max q.1 q.2 ≤ 10000)
def longSubsidiary (d : Date) (s : SubsidiaryHistory) :=
  sufficientYears d s.taxableREITSubsidiarySince 3 && controlHistory d s

structure ReitSeparation where
  eitherAReit : Bool := false
  bothImmediatelyAfter : Bool := false
  distributingReitSince : Option Date := none
  controlled : Option SubsidiaryHistory := none
  subsidiarySpinOnlyAssetsOfTheseTRS : List SubsidiaryHistory := []
  deriving Repr, FromJson, ToJson
def validReitSpin (d : Date) (s : ReitSeparation) :=
  let h := fun (u : SubsidiaryHistory) =>
    u.taxableREITSubsidiarySince.valid && u.continuousControlSince.valid &&
      powerValid u.minimumPowerDuringPeriod &&
      u.intermediatePartnershipProfitAndCapitalBP.all (fun q => max q.1 q.2 ≤ 10000)
  (anniversaryBefore d 3).valid && s.distributingReitSince.all (·.valid) &&
    s.controlled.all h && s.subsidiarySpinOnlyAssetsOfTheseTRS.all h
def deemedTRS (d : Date) (s : ReitSeparation) :=
  !s.subsidiarySpinOnlyAssetsOfTheseTRS.isEmpty && s.subsidiarySpinOnlyAssetsOfTheseTRS.all (longSubsidiary d)
def reitHistory (d : Date) (s : ReitSeparation) :=
  s.distributingReitSince.any (fun t => sufficientYears d t 3) &&
    (s.controlled.any (longSubsidiary d) || deemedTRS d s)
def reitAllowed (d : Date) (s : ReitSeparation) := !s.eitherAReit || s.bothImmediatelyAfter || reitHistory d s
def oldReit (capital : Nat) : ReitSeparation :=
  ⟨true,false,some ⟨2022,6,1⟩,none,[⟨⟨2022,6,1⟩,⟨2022,6,1⟩,⟨8000,[8000]⟩,[(8000,capital)]⟩]⟩
theorem partnership_control_in_reit_chain :
    reitAllowed spinDay (oldReit 8000) ∧ ¬reitAllowed spinDay (oldReit 7999) ∧
    ¬reitAllowed spinDay {oldReit 8000 with distributingReitSince := some ⟨2022,6,2⟩} ∧
    reitAllowed spinDay {oldReit 7999 with bothImmediatelyAfter := true} := by decide +kernel

def reitRows355 (day : Date) (xs : List ReitSeparation) (ok : Bool) : List Finding :=
  let any := fun (p : ReitSeparation → Bool) => instructionIf (ok && xs.any p)
  [any (fun r => !reitAllowed day r) "Disallow §355 and related §356 for the REIT distribution.",
   any (·.bothImmediatelyAfter) "Both issuers are REITs immediately after distribution.",
   any (reitHistory day) "The taxable subsidiary exception applies.",
   any (fun r => r.distributingReitSince.any (fun t => sufficientYears day t 3)) "Distributing was a REIT throughout three years.",
   any (fun r => r.controlled.any (fun s => sufficientYears day s.taxableREITSubsidiarySince 3))
     "Taxable REIT subsidiary throughout three years.",
   any (fun r => r.controlled.any (controlHistory day)) "Continuous direct or indirect control.",
   any (deemedTRS day) "Qualifying subsidiary distribution and assets, with profits and capital each reaching 80% in intervening partnerships."]
end TaxLaw.CorporateEarningsLaw
