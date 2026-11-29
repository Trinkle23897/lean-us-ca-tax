import TaxLaw.MedicalProducts

namespace TaxLaw.Products
open SourceReading Lean California

/-- A provision-specific exemption finding. Not granted never means
    taxable under other rules. Consumer status concerns the later sale;
    it does not by itself exempt the seller's purchase. -/
inductive Effect where
  | noGrant | exemptBoth | exemptSale | exemptUse | consumer | specifiedRate (reductionPPM : Nat)
  deriving Repr, ToJson, DecidableEq

structure Result where
  provision : String
  effect : Effect
  deriving Repr, ToJson, DecidableEq

def on (n : String) (condition : Bool) (effect : Effect := .exemptBoth) : Result :=
  ⟨n, if condition then effect else .noGrant⟩

def rule {α : Type} (decideIt : α → Result) (n : String) :=
  checked (fun p => (decideIt p).provision == n) (fun p => (decideIt p).effect == .noGrant)
          (fun p => (decideIt p).effect) (fun _ => Effect.noGrant) (fun p => (decideIt p).effect)
          (by intro p _; split <;> simp_all)

inductive Seller where
  | flag (nonprofitVeteran usa proceedsExclusive : Bool)
  | warBracelet (charitable214 americanPrisoner proceedsExclusive : Bool)
  | lapelPin (congress2301OrSubdivision temporaryForeignWarMemorial : Bool)
  | youth (listedOrSchoolOrNonprofitSportsCitizenship foodDrinkOrMemberMade
      eventNotRetailOutlet proceedsExclusive : Bool)
  | art (nondiscriminatory501c3PrimarilyServesEnumerated artistMemberOrClient
      irregular proceedsExclusive : Bool) (priceCents : Nat)
  | yearbook (listedSchoolEntity toStudentsPreparedForOrBy : Bool)
  | shelter (auctionByOrAffiliated23701d bidFundsActuallyUsed : Bool) (eventsIn12Months : Nat)
  | chronic (year : Nat) (qualifying23701dThrift usedGoods fundingServices : Bool) (spent net : Nat)
  | militaryThrift (onInstallation society1033PartnerAssistingNeedy : Bool)
  | auxiliary (authorizedPTAOrNurseryOrLibrary nongovernmental profitsForPurpose : Bool)
  | rummage (authorizedCityCountyMuseumAux nonState profitsForPurpose : Bool) (priorConsecutiveYears : Nat)
  | elderly (lowIncomeSenior governmentOrNonprofitPublicProgram : Bool) (price cost : Nat)
  | poverty (charitable214 organizationMade assistingRecipient : Bool)
  | children (year : Nat) (newClothingToCharitable23701dForPoverty freeNeedyElementary : Bool)
  | commonKitchen (regularToEqualShareResidentOwner consumed : Bool) (age : Nat)
  deriving Repr, ToJson, FromJson

def charity : Seller → Result
  | .flag a b c => on "6359.3" (a && b && c) .consumer
  | .warBracelet a b c => on "6360" (a && b && c) .consumer
  | .lapelPin a b => on "6360.1" (a && b)
  | .youth a b c d => on "6361" (a && b && c && d) .consumer
  | .art a b c d cents => on "6361.1" (a && b && c && d && cents ≤ 2000) .consumer
  | .yearbook a b => on "6361.5" (a && b) .consumer
  | .shelter a b count => on "6363.2" (a && b && count == 1)
  | .chronic year a b c spent net => on "6363.3" (year < 2029 && a && b && c && 4*spent ≥ 3*net)
  | .militaryThrift a b => on "6363.4" (a && b)
  | .auxiliary a b c => on "6370" (a && b && c) .consumer
  | .rummage a b c n => on "6370.5" (a && b && c && n ≥ 5) .consumer
  | .elderly a b p cost => on "6374" (a && b && p ≤ cost)
  | .poverty a b c => on "6375" (a && b && c)
  | .children year a b => on "6375.5" (year ≥ 2014 && a && b)
  | .commonKitchen a b age => on "6376.5" (a && b && age ≥ 62)

def warBracelet : Article "CA:6360" := ⟨rule charity "6360"⟩
def youth : Article "CA:6361" := ⟨rule charity "6361"⟩
def auxiliary : Article "CA:6370" := ⟨rule charity "6370"⟩
def mealAtCost : Article "CA:6374" := ⟨rule charity "6374"⟩
def assisted : Article "CA:6375" := ⟨rule charity "6375"⟩
def flag : Article "CA:6359.3" := ⟨rule charity "6359.3"⟩
def pin : Article "CA:6360.1" := ⟨rule charity "6360.1"⟩
def art : Article "CA:6361.1" := ⟨rule charity "6361.1"⟩
def yearbook : Article "CA:6361.5" := ⟨rule charity "6361.5"⟩
def auction : Article "CA:6363.2" := ⟨rule charity "6363.2"⟩
def chronic : Article "CA:6363.3" := ⟨rule charity "6363.3"⟩
def military : Article "CA:6363.4" := ⟨rule charity "6363.4"⟩
def rummage : Article "CA:6370.5" := ⟨rule charity "6370.5"⟩
def clothing : Article "CA:6375.5" := ⟨rule charity "6375.5"⟩
def commonKitchen : Article "CA:6376.5" := ⟨rule charity "6376.5"⟩

theorem nonprofit_boundaries :
    (charity (.art true true true true 2000)).effect = .consumer ∧
    (charity (.art true true true true 2001)).effect = .noGrant ∧
    (charity (.chronic 2025 true true true 75 100)).effect = .exemptBoth ∧
    (charity (.shelter true true 2)).effect = .noGrant := by decide +kernel

end TaxLaw.Products
