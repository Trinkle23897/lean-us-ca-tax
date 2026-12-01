import TaxLaw.CheckCorporateGovernorLoss

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

namespace LossThreshold

inductive Path where
  | directTrade | partnershipShare | indirectPartnershipShare | sShare | indirectSShare
  | rental | farming | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure BusinessItem where
  source : Path
  netCents : Int
  deriving Repr, ToJson, FromJson

inductive FilingAGI where
  | federal (withoutNolCents : Int)
  | registeredDomesticPartnerOrFormer (asSpouseOrFormerWithStateFilingStatusWithoutNolCents : Int)
  deriving Repr, ToJson, FromJson

def modified : FilingAGI → Int
  | .federal n | .registeredDomesticPartnerOrFormer n => n

structure Individual where
  receiptsLessExpenses : List BusinessItem
  agiWithout172 : FilingAGI
  deriving Repr, ToJson, FromJson

def netBusiness (t : Individual) :=
  ((t.receiptsLessExpenses.filter (·.source != .other)).map BusinessItem.netCents).sum

def includedIncome (i : BusinessItem) :=
  match i.source with
  | .directTrade | .partnershipShare | .indirectPartnershipShare | .sShare
  | .indirectSShare | .rental | .farming => i.netCents
  | .other => 0

def individualThreshold (x : Individual) :=
  netBusiness x ≥ 100000000 && modified x.agiWithout172 ≥ 100000000

def IndividualLimit (x : Individual) :=
  ¬((x.receiptsLessExpenses.map includedIncome).sum < 100000000 ∨ modified x.agiWithout172 < 100000000)

theorem both_tests (x : Individual) : individualThreshold x ↔ IndividualLimit x := by
  have e (rows : List BusinessItem) :
      ((rows.filter (·.source != .other)).map BusinessItem.netCents).sum = (rows.map includedIncome).sum := by
    induction rows with
    | nil => rfl
    | cons r rs ih => cases h : r.source <;> simp [includedIncome, h, ih]
  simp [individualThreshold, IndividualLimit, netBusiness, e]

def companyThreshold (incomeCents : Int) := decide (100000000 ≤ incomeCents)

inductive Origin where
  | operating
  | proclaimed (facts : EmergencyLoss.Disaster)
  | separateDisasterStatute (citation : String)
  deriving Repr, ToJson, FromJson

def protectedLoss : Origin → Bool
  | .operating => false
  | .proclaimed d => EmergencyLoss.covered d
  | .separateDisasterStatute _ => true

def ProtectedLot : Origin → Prop
  | .operating => False
  | .proclaimed d => EmergencyLoss.Declared d
  | .separateDisasterStatute _ => True

theorem disaster_exception (x : Origin) : protectedLoss x ↔ ProtectedLot x := by
  cases x <;> simp [protectedLoss,ProtectedLot,EmergencyLoss.proclaimed_area]

structure Lot where
  origin : Origin
  lossYearBegan : Nat
  otherwiseEligibleCarryCents : Nat
  capacityBeforeOlderLossesCents : Nat
  olderEligibleLossesCents : Nat
  olderProtectedLossesCents : Nat
  earlierDenialUnderSameSuspensionCents : Nat
  deriving Repr, ToJson, FromJson

def reliable (x : Lot) :=
  x.lossYearBegan ≤ 2025 && x.olderProtectedLossesCents ≤ x.olderEligibleLossesCents &&
  (!protectedLoss x.origin || x.earlierDenialUnderSameSuspensionCents == 0) &&
  match x.origin with
  | .separateDisasterStatute s => s != ""
  | _ => true

structure LossEffect where
  allowedCents : Nat
  deniedBySuspensionCents : Nat
  unabsorbedCents : Nat
  totalExtensionYearsForLot : Nat
  additionalYearsThisReturn : Nat
  deriving Repr, DecidableEq, ToJson

def lossYears (originYear : Nat) := if originYear < 2024 then 3 else if originYear == 2024 then 2 else 1

def applyLot (highIncome : Bool) (x : Lot) : Option LossEffect :=
  if !reliable x then none else
    let absentBar := min x.otherwiseEligibleCarryCents (x.capacityBeforeOlderLossesCents - x.olderEligibleLossesCents)
    let protectedRoom := x.capacityBeforeOlderLossesCents - x.olderProtectedLossesCents
    let allowed := if !highIncome then absentBar else
      if protectedLoss x.origin then min x.otherwiseEligibleCarryCents protectedRoom else 0
    let denied := absentBar - allowed
    let extended := if denied + x.earlierDenialUnderSameSuspensionCents == 0 then 0 else lossYears x.lossYearBegan
    some ⟨allowed, denied, x.otherwiseEligibleCarryCents - allowed, extended,
      if x.earlierDenialUnderSameSuspensionCents == 0 then extended else 0⟩

def Used (x : Lot) (older used : Nat) :=
  used ≤ x.otherwiseEligibleCarryCents ∧ used ≤ x.capacityBeforeOlderLossesCents - older ∧
  (used = x.otherwiseEligibleCarryCents ∨ used = x.capacityBeforeOlderLossesCents - older)

def Extension (x : Lot) (v : LossEffect) :=
  ((v.deniedBySuspensionCents = 0 ∧ x.earlierDenialUnderSameSuspensionCents = 0 ∧
      v.totalExtensionYearsForLot = 0) ∨
   ((0 < v.deniedBySuspensionCents ∨ 0 < x.earlierDenialUnderSameSuspensionCents) ∧
    ((x.lossYearBegan ≤ 2023 ∧ v.totalExtensionYearsForLot = 3) ∨
     (x.lossYearBegan = 2024 ∧ v.totalExtensionYearsForLot = 2) ∨
     (x.lossYearBegan = 2025 ∧ v.totalExtensionYearsForLot = 1)))) ∧
   v.additionalYearsThisReturn = if x.earlierDenialUnderSameSuspensionCents > 0 then 0 else v.totalExtensionYearsForLot

theorem period_fixed (x : Lot) (v : LossEffect) (bound : x.lossYearBegan ≤ 2025) :
    Extension x v ↔
      (if v.deniedBySuspensionCents + x.earlierDenialUnderSameSuspensionCents == 0 then 0
       else lossYears x.lossYearBegan) = v.totalExtensionYearsForLot ∧
      (if x.earlierDenialUnderSameSuspensionCents == 0 then v.totalExtensionYearsForLot else 0) =
        v.additionalYearsThisReturn := by
  simp [Extension, lossYears]
  grind

def ThisLoss (suspended : Prop) (x : Lot) (v : LossEffect) :=
  reliable x ∧ Extension x v ∧ v.allowedCents + v.unabsorbedCents = x.otherwiseEligibleCarryCents ∧
  ((suspended ∧ ¬ProtectedLot x.origin ∧ v.allowedCents = 0 ∧ Used x x.olderEligibleLossesCents v.deniedBySuspensionCents) ∨
   (suspended ∧ ProtectedLot x.origin ∧ v.deniedBySuspensionCents = 0 ∧ Used x x.olderProtectedLossesCents v.allowedCents) ∨
   (¬suspended ∧ v.deniedBySuspensionCents = 0 ∧ Used x x.olderEligibleLossesCents v.allowedCents))

theorem by_vintage (high : Bool) (x : Lot) (v : LossEffect) :
    applyLot high x = some v ↔ ThisLoss (high = true) x v := by
  by_cases ready : reliable x
  · have info : x.lossYearBegan ≤ 2025 ∧ x.olderProtectedLossesCents ≤ x.olderEligibleLossesCents := by
      simp [reliable] at ready
      grind
    have cancel : min x.otherwiseEligibleCarryCents (x.capacityBeforeOlderLossesCents - x.olderEligibleLossesCents) -
        min x.otherwiseEligibleCarryCents (x.capacityBeforeOlderLossesCents - x.olderProtectedLossesCents) = 0 := by
      omega
    cases v
    cases high <;> cases d : protectedLoss x.origin <;>
      simp [applyLot, ThisLoss, Used, period_fixed _ _ info.1, ready, ← disaster_exception, d, cancel] <;> grind
  · simp [applyLot, ThisLoss, ready]

def company (x : Int × Lot) := applyLot (companyThreshold x.1) x.2
def individual (x : Individual × Lot) := applyLot (individualThreshold x.1) x.2

theorem company_threshold (x : Int × Lot) (v : LossEffect) :
    company x = some v ↔ ThisLoss (¬x.1 < 100000000) x.2 v := by
  simp [company, by_vintage, companyThreshold]

theorem individual_threshold (x : Individual × Lot) (v : LossEffect) :
    individual x = some v ↔ ThisLoss (IndividualLimit x.1) x.2 v := by
  simp [individual, by_vintage, both_tests]

def loss : Lot := ⟨.operating,2024,200000000,100000000,99999999,0,0⟩
def rental : Individual := ⟨[⟨.rental,55000000⟩,⟨.indirectSShare,45000000⟩], .federal 100000000⟩
def lossGap := "核实损失年度、较早亏损余额和灾损保护的专门依据"
def stateNOL := established lossGap company_threshold (100000000,loss)
def personalNOL := established lossGap individual_threshold (rental,loss)

theorem one_cent_extends_entire_vintage :
    individual (rental,loss) = some ⟨0,1,200000000,2,2⟩ ∧
    company (100000000,{loss with olderEligibleLossesCents := 100000000}) = some ⟨0,0,200000000,0,0⟩ ∧
    company (100000000,{loss with earlierDenialUnderSameSuspensionCents := 500}) =
      some ⟨0,1,200000000,2,0⟩ ∧
    individual ({rental with agiWithout172 := .federal 99999999},loss) = some ⟨1,0,199999999,0,0⟩ := by
  decide +kernel

end LossThreshold
end TaxLaw.CheckCorporate
