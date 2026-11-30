import TaxLaw.MarketEntries
import TaxLaw.PropertyClassesAndBases
import TaxLaw.EarlierExemptions
import TaxLaw.LienValues

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive OwnerForm where
  | single | multiple | condominium | cooperative | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive VeteranTitle where
  | couple | separate | outsideCoowner | survivingCoowner | cooperative
  deriving Repr, DecidableEq, ToJson, FromJson

namespace ExemptionJSON
deriving instance Repr, FromJson, ToJson for Relief.MilitaryService, Relief.Past, Relief.PastCase
end ExemptionJSON

def campaignRow : Relief.MilitaryService → Nat
  | .conflict w _ => 2+w
  | .firstNicaragua => 29
  | .secondNicaragua => 30
  | .yangtze => 31
  | .otherCampaign _ => 32

def emergencyRow : Relief.Past → Nat
  | .placer => 9 | .januaryStorms _ => 10 | .kern => 11 | _ => 8

structure AnnualVeteranLimits where
  basic : Nat
  increased : Nat
  incomeCeiling : Nat
  temporaryCeiling : Nat
  temporarySwitch : Nat
  deriving DecidableEq, Repr, FromJson, ToJson

/-- Published BOE limits in dollars. Subsequent values require the relevant BOE table. -/
def indexedVeteranLimits (on : California.Date) (later : Option AnnualVeteranLimits) :=
  if !on.valid then none else
  match on.year with
  | 2025 => some (AnnualVeteranLimits.mk 175298 262950 78718 0 0)
  | 2026 => some ⟨180671,271009,81131,0,0⟩
  | 2027 => some ⟨185889,278836,83474,1000000,371778⟩
  | _ => later.filter fun v => on.year > 2027 && v.basic > 0 && v.basic ≤ v.increased &&
            (!Relief.laterYears on.year || (v.temporarySwitch > 0 && v.temporaryCeiling ≥ v.temporarySwitch))

structure VeteranProofs where
  electronicVALetter : Bool := false
  survivorVeteranLivedThereAtDeath : Bool := false
  deathYearJan1Resident : Bool := false
  qualifiedLifetimeOrPre2024 : Bool := false
  survivorDeceasedWasDisabled : Bool := false
  limbOrBlindInjuryFromService : Bool := false
  specialDocumentation : Bool := false
  propertyOccupiedBySpouse : Bool := false
  deriving Repr, ToJson, FromJson

def survivorClaim : Relief.Claimant → Bool
  | .survivor .. => true
  | _ => false

def veteranSpecial (x : Relief.ClaimantCase) (p : VeteranProofs) :=
  let survivor := survivorClaim x.claimant
  let occupied := match x.occupation with
    | .principal => true
    | .careFacility _ would _ outside => would && !outside
    | _ => false
  let identity := match x.claimant with
    | .veteran active period benefits r =>
      active && period && benefits && r.disabilityPercent ≤ 100 &&
        (((r.blindEach5of200OrFieldAtMost5 || r.limbsLostUnderStatutoryDefinition ≥ 2) && p.limbOrBlindInjuryFromService) ||
          ((r.disabilityPercent == 100 || r.compensationAt100ForUnemployability) && r.totalFromServiceInjuryOrDisease))
    | .survivor u _ active disease connected =>
      u && p.survivorVeteranLivedThereAtDeath && p.deathYearJan1Resident &&
        p.survivorDeceasedWasDisabled && (p.qualifiedLifetimeOrPre2024 || active || disease || connected)
  identity && (occupied || (!survivor && p.propertyOccupiedBySpouse)) && p.specialDocumentation &&
    x.eligibleOwnershipCents > 0 && RealLaw.evidence x

structure VeteranGrant where
  temporaryApplied : Bool
  basicSubstitution : Bool
  lowIncome : Bool
  exemptCents : Nat
  taxableRemainderCents : Nat
  deriving DecidableEq, Repr, ToJson

/-- Maintain the 2025 core assessment. The temporary schedule runs only for
    liens from 2027 through 2031. Value and exemption refer to the eligible
    ownership interest on this grant, not the interests of unrelated coowners. -/
def veteranGrant (old : Bool) (year : Nat) (v : AnnualVeteranLimits)
    (p : VeteranProofs) (x : Relief.ClaimantCase) : Option VeteranGrant := do
  let low := x.annualHouseholdIncome ≤ v.incomeCeiling
  let enhanced := low && x.annualLowIncomeClaim
  let special := Relief.laterYears year && veteranSpecial x p
  guard (!special || (x.eligibleOwnershipCents == x.assessedCents && (!low || x.annualLowIncomeClaim)))
  let substitute := special && !low && x.assessedCents ≤ 100*v.temporarySwitch
  let temporary := special && !substitute
  let cap := min x.eligibleOwnershipCents (100*v.temporaryCeiling)
  let amount ← if temporary then
      some (if enhanced then cap else (cap+1)/2)
    else (RealLaw.veteranAmount old x).map fun base =>
      let limit := if enhanced then v.increased else v.basic
      if year = 2025 then base.exemptCents
      else if base.allowed then min x.eligibleOwnershipCents (100*limit) else 0
  return ⟨temporary,substitute,enhanced,amount,x.assessedCents-amount⟩


structure DwellingEvidence where
  restricted : Bool := false
  damaged : Bool := false
  destroyed : Bool := false
  former : Bool := false
  emergency : Bool := false
  sameTitle : Bool := false
  plansReturn : Bool := false
  care : Bool := false
  wouldLive : Bool := false
  noOutsideTenant : Bool := false
  deriving Repr, DecidableEq, ToJson

def dwellingEvidence : Realty.Occupation → DwellingEvidence
  | .principal => {}
  | .rentedOrVacantOrBuildingOrSecondHome => {restricted := true}
  | .damaged r _ i => {damaged := true, former := r, plansReturn := i}
  | .destroyed prior emergency same intent =>
    {destroyed := true, former := prior, emergency := emergency, sameTitle := same, plansReturn := intent}
  | .careFacility receiving would intent outside =>
    {care := true, former := receiving, wouldLive := would, plansReturn := intent, noOutsideTenant := !outside}

structure VeteranIdentity where
  service : Bool := false
  spouse : Bool := false
  activeDeath : Bool := false
  qualifiedPrior : Bool := false
  disease : Bool := false
  connected : Bool := false
  blind : Bool := false
  limb : Bool := false
  total : Bool := false
  deriving Repr, DecidableEq, ToJson

def veteranIdentity : Relief.Claimant → VeteranIdentity
  | .veteran service period va d =>
    {service := service && period && va, blind := d.blindEach5of200OrFieldAtMost5,
     limb := d.limbsLostUnderStatutoryDefinition ≥ 2,
     total := (d.disabilityPercent == 100 || d.compensationAt100ForUnemployability) && d.totalFromServiceInjuryOrDisease}
  | .survivor u q a d c =>
    {spouse := u, activeDeath := a, qualifiedPrior := q, disease := d, connected := a || d || c}

structure HomeExemptionFacts where
  authorizedLevyPPM : Nat := 10000
  constitutionalTestsAndRegularClaimMet : Bool := false
  serviceQualifiesIndependently : Bool := false
  kind : OwnerForm := .single
  holding : VeteranTitle := .separate
  lien : California.Date := ⟨2025,1,1⟩
  proofs : VeteranProofs := {}
  vet : Option Relief.ClaimantCase := none
  home : Option Relief.Sheltered := none
  campaign : Option Relief.MilitaryService := none
  historic : Option Relief.PastCase := none
  later : Option AnnualVeteranLimits := none
  valuation : Option AssessedPropertyRecord := none
  deriving Repr, FromJson, ToJson

structure OwnerTaxResult where
  earlierText : Bool
  limits : Option AnnualVeteranLimits
  campaignIndex : Option Nat
  ordinaryExemptionCents : Nat
  disability : Option VeteranGrant
  specialYear : Bool
  cooperativeChargeReduction : Bool
  pastPreserved : Bool
  ownerPresent : Bool
  assigned : Option Relief.Assignment
  taxableCents : Option Nat
  adValoremCents : Option Nat
  deriving Repr, DecidableEq, ToJson

def ownerTaxBill (x : HomeExemptionFacts) : OwnerTaxResult :=
  let old := x.lien.stamp < 20251010
  let limits := indexedVeteranLimits x.lien x.later
  let historic := x.historic.any (fun z => z.qualifiedAsOf.valid && Relief.preserved z &&
    (Relief.disasterData z.disaster).2.1 < x.lien.stamp)
  let home := x.home.map fun h => if historic then {h with occupation := .principal} else h
  let market := (x.valuation.map classifyLevy).bind (·.ordinarilyAssessedCents)
  let total := if x.valuation.isSome then market else
    (x.vet.map (·.assessedCents)).orElse (fun _ => home.map (fun h => h.shelterCents+h.landCents))
  let agreed := x.lien.valid && total.any fun b =>
    x.vet.all (·.assessedCents == b) && home.all (fun h => h.landCents+h.shelterCents == b && RealLaw.datesInOrder h.filing)
  let disabled := x.vet.bind fun z => if agreed then
    limits.bind (fun v => veteranGrant old x.lien.year v x.proofs z) else none
  let period := x.campaign.filter Relief.designated
  let veteranReady := agreed && (!x.vet.isSome || disabled.isSome)
  let claimed := disabled.any (·.exemptCents > 0)
  let regular := veteranReady && !claimed && x.constitutionalTestsAndRegularClaimMet &&
    (period.isSome || x.serviceQualifiesIndependently)
  let ordinary := if regular then min 400000 (total.getD 0) else 0
  let assign := (home.filter fun _ => veteranReady).map fun h =>
    Relief.dwelling {h with anyOwnerVeteranExemption := h.anyOwnerVeteranExemption || claimed || regular}
  let owner := (assign.map fun z => z.shelter+z.land).getD 0
  let net := (total.filter fun _ => veteranReady &&
    (!home.any (·.anyOwnerVeteranExemption) || claimed || regular)).map fun b =>
      b-ordinary-owner-(disabled.map (·.exemptCents)).getD 0
  { earlierText := old
    limits := limits
    campaignIndex := period.map campaignRow
    ordinaryExemptionCents := ordinary
    disability := disabled
    specialYear := x.lien.valid && Relief.laterYears x.lien.year
    cooperativeChargeReduction := claimed && x.holding == .cooperative
    pastPreserved := historic
    ownerPresent := home.any fun h => Relief.owns h.title && Realty.occupied h.occupation
    assigned := assign
    taxableCents := net
    adValoremCents := net.map fun b => (b*x.authorizedLevyPPM+500000)/1000000 }

def applyOwnerTaxBill (x : HomeExemptionFacts) := some (ownerTaxBill x)
def displacedVeteran (year : Nat) : HomeExemptionFacts :=
  {lien := ⟨year,1,1⟩, vet := some RealLaw.destroyedVet,
   home := some ⟨.owner,.destroyed true true true true,.carried,false,0,70000000⟩}

def veteranTitle (year value income : Nat) : HomeExemptionFacts :=
  {lien := ⟨year,1,1⟩, proofs := {specialDocumentation := true},
   vet := some {Relief.veteran income value with assessedCents := 100*value}}

def pastDwelling (county : String) (disaster : Relief.Past) : HomeExemptionFacts :=
  {home := some ⟨.saleContract,.rentedOrVacantOrBuildingOrSecondHome,.carried,false,150000,50000000⟩,
   historic := some ⟨county,disaster,true,⟨2009,1,1⟩,true,true⟩}

def assessedOwner : HomeExemptionFacts :=
  {valuation := some (assessedParcel true),
   home := some ⟨.owner,.principal,.carried,false,300000,30300000⟩}

theorem sb663_changes_destroyed_dwelling :
    (ownerTaxBill (displacedVeteran 2025)).taxableCents = some 69300000 ∧
    (ownerTaxBill (displacedVeteran 2026)).taxableCents = some 42899100 ∧
    (ownerTaxBill (displacedVeteran 2026)).assigned.map (·.land) = some 0 := by decide +kernel

theorem special_switch_inclusive :
    (ownerTaxBill (veteranTitle 2027 371778 83475)).disability.map (·.basicSubstitution) = some true ∧
    (ownerTaxBill (veteranTitle 2027 371779 83475)).taxableCents = some 18588950 ∧
    (ownerTaxBill (veteranTitle 2027 371779 83474)).taxableCents = some 0 ∧
    (ownerTaxBill (veteranTitle 2032 371779 83474)).specialYear = false := by decide +kernel

theorem ownership_share_and_land_balance :
    (ownerTaxBill {vet := some (Relief.veteran 78718 150000)}).taxableCents = some 55000000 ∧
    (ownerTaxBill assessedOwner).assigned.map (·.land) = some 400000 ∧
    (ownerTaxBill assessedOwner).adValoremCents = some 299000 := by decide +kernel

def residenceBill205Rows (x : HomeExemptionFacts) : TradeRows :=
  let v := ownerTaxBill x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let onDuty (n : Nat) := ok (v.campaignIndex == some n)

  [[pay x.constitutionalTestsAndRegularClaimMet v.ordinaryExemptionCents],
   [ok (v.campaignIndex.any (fun z => z < 28))],
   [onDuty 2],
   [onDuty 3],
   [onDuty 4],
   [onDuty 5],
   [onDuty 6],
   [onDuty 7],
   [onDuty 8],
   [onDuty 9],
   [onDuty 10],
   [onDuty 11],
   [onDuty 12],
   [onDuty 13],
   [onDuty 14],
   [onDuty 15],
   [onDuty 16],
   [onDuty 17],
   [onDuty 18],
   [onDuty 19],
   [onDuty 20],
   [onDuty 21],
   [onDuty 22],
   [onDuty 23],
   [onDuty 24],
   [onDuty 25],
   [onDuty 26],
   [onDuty 27],
   [ok (v.campaignIndex.any (fun z => z >= 29))],
   [onDuty 29],
   [onDuty 30],
   [onDuty 31],
   [onDuty 32]]

def residenceBill218Rows (x : HomeExemptionFacts) : TradeRows :=
  let v := ownerTaxBill x
  let ok (b : Bool) := traceIf b "Applicable"
  let blocked := v.disability.any (·.exemptCents > 0)
  let hu := (x.home.map fun z => dwellingEvidence z.occupation).getD {}
  let lived := v.ownerPresent
  let form (k : OwnerForm) := ok (lived && x.kind == k)

  [[centProjection v.assigned (fun z => z.shelter+z.land)],
   [ok (hu.restricted || blocked || v.ordinaryExemptionCents > 0 || x.home.any (·.anyOwnerVeteranExemption))],
   [ok (hu.damaged && lived)],
   [ok (hu.destroyed && lived)],
   [ok (hu.care && lived)],
   [ok hu.wouldLive],
   [ok hu.plansReturn],
   [ok hu.noOutsideTenant],
   [ok x.home.isSome],
   [ok (x.home.any (fun z => Relief.owns z.title))],
   [ok x.home.isSome],
   [ok lived],
   [form .single],
   [form .multiple],
   [form .condominium],
   [form .cooperative],
   [centProjection v.assigned (·.shelter), centProjection v.assigned (·.land)]]

def residenceBill205_5ARows (x : HomeExemptionFacts) : TradeRows :=
  let v := ownerTaxBill x
  let ok (b : Bool) := traceIf b "Applicable"
  let earlier := v.earlierText && v.limits.isSome
  let increased := v.disability.any (·.lowIncome)
  let blocked := v.disability.any (·.exemptCents > 0)
  let hasShare := x.vet.any (·.eligibleOwnershipCents > 0)
  let id := (x.vet.map fun z => veteranIdentity z.claimant).getD {}
  let vu := (x.vet.map fun z => dwellingEvidence z.occupation).getD {}
  let grant (b : Bool) := centProjection (v.disability.filter fun _ => b) (·.exemptCents)
  let title (b : Bool) (t : VeteranTitle) := ok (b && hasShare && x.holding == t)

  [[grant (earlier && id.service)],
   [ok (earlier && (id.service || id.activeDeath))],
   [ok (earlier && id.service)],
   [ok (earlier && id.activeDeath)],
   [ok (earlier && id.service && vu.care && vu.wouldLive && vu.noOutsideTenant)],
   [grant (earlier && id.spouse)],
   [ok (earlier && id.qualifiedPrior)],
   [ok (earlier && id.disease)],
   [grant (earlier && id.spouse && increased)],
   [grant (earlier && id.spouse && id.activeDeath)],
   [ok (earlier && id.spouse && vu.care && vu.wouldLive && vu.noOutsideTenant)],
   [ok (earlier && hasShare)],
   [title earlier .couple],
   [title earlier .separate],
   [title earlier .outsideCoowner],
   [title earlier .survivingCoowner],
   [title earlier .cooperative],
   [ok (earlier && (id.blind || id.limb || id.total))],
   [ok (earlier && x.proofs.electronicVALetter)],
   [ok (x.vet.any (fun z => earlier && z.timelyBasicClaimAndEvidence))],
   [ok (earlier && blocked)],
   [cashProjection (v.limits.filter fun _ => earlier) (fun z => z.incomeCeiling)],
   [cashProjection (v.limits.filter fun _ => earlier) (fun z => if increased then z.increased else z.basic)],
   [ok (earlier && x.lien.year ≥ 2017)],
   [traceIf (earlier && x.vet.isSome) "Assessor may issue preliminary eligibility electronically or in writing"]]

def residenceBill205_5Rows (x : HomeExemptionFacts) : TradeRows :=
  let v := ownerTaxBill x
  let ok (b : Bool) := traceIf b "Applicable"
  let special := v.disability.any (·.temporaryApplied)
  let normal := !v.earlierText && !special && v.limits.isSome
  let increased := v.disability.any (·.lowIncome)
  let blocked := v.disability.any (·.exemptCents > 0)
  let hasShare := x.vet.any (·.eligibleOwnershipCents > 0)
  let id := (x.vet.map fun z => veteranIdentity z.claimant).getD {}
  let vu := (x.vet.map fun z => dwellingEvidence z.occupation).getD {}
  let grant (b : Bool) := centProjection (v.disability.filter fun _ => b) (·.exemptCents)
  let title (b : Bool) (t : VeteranTitle) := ok (b && hasShare && x.holding == t)

  [[grant (normal && id.service)],
   [ok (normal && (id.service || id.activeDeath))],
   [ok (normal && id.service)],
   [ok (normal && id.activeDeath)],
   [ok (normal && id.service && (vu.care || vu.destroyed))],
   [ok (normal && vu.care && vu.wouldLive && vu.noOutsideTenant)],
   [ok (normal && vu.destroyed && vu.emergency)],
   [ok (normal && vu.destroyed && vu.former)],
   [ok (normal && vu.destroyed && vu.sameTitle)],
   [ok (normal && vu.destroyed && vu.plansReturn)],
   [ok (x.vet.any (fun z => normal && vu.destroyed && z.annualLowIncomeClaim))],
   [grant (normal && id.spouse)],
   [ok (normal && id.qualifiedPrior)],
   [ok (normal && id.disease)],
   [grant (normal && id.spouse && increased)],
   [grant (normal && id.spouse && id.activeDeath)],
   [ok (normal && id.spouse && vu.care && vu.wouldLive && vu.noOutsideTenant)],
   [ok (normal && hasShare)],
   [title normal .couple],
   [title normal .separate],
   [title normal .outsideCoowner],
   [title normal .survivingCoowner],
   [title normal .cooperative],
   [ok (normal && (id.blind || id.limb || id.total))],
   [ok (normal && x.proofs.electronicVALetter)],
   [ok (x.vet.any (fun z => normal && z.timelyBasicClaimAndEvidence))],
   [ok (normal && blocked)],
   [cashProjection (v.limits.filter fun _ => normal) (fun z => z.incomeCeiling)],
   [cashProjection (v.limits.filter fun _ => normal) (fun z => if increased then z.increased else z.basic)],
   [ok (normal && x.lien.year ≥ 2017)],
   [traceIf (normal && x.vet.isSome) "Assessor may issue preliminary eligibility electronically or in writing"]]

def residenceBill205_5_1Rows (x : HomeExemptionFacts) : TradeRows :=
  let v := ownerTaxBill x
  let ok (b : Bool) := traceIf b "Applicable"
  let special := v.disability.any (·.temporaryApplied)
  let fallback := v.disability.any (·.basicSubstitution)
  let increased := v.disability.any (·.lowIncome)
  let blocked := v.disability.any (·.exemptCents > 0)
  let hasShare := x.vet.any (·.eligibleOwnershipCents > 0)
  let id := (x.vet.map fun z => veteranIdentity z.claimant).getD {}
  let vu := (x.vet.map fun z => dwellingEvidence z.occupation).getD {}
  let grant (b : Bool) := centProjection (v.disability.filter fun _ => b) (·.exemptCents)
  let title (b : Bool) (t : VeteranTitle) := ok (b && hasShare && x.holding == t)

  [[grant (special && !id.spouse)],
   [ok (x.vet.any (fun z => v.specialYear && hasShare && veteranSpecial z x.proofs))],
   [ok (v.specialYear && (id.blind || id.limb || id.total))],
   [grant (special && !id.spouse && increased)],
   [grant (fallback && !id.spouse)],
   [ok (v.limits.any (fun z => v.specialYear && x.vet.any (·.assessedCents ≤ 100*z.temporarySwitch)))],
   [ok (v.limits.any (fun z => v.specialYear && x.vet.any (·.annualHouseholdIncome > z.incomeCeiling)))],
   [ok (v.specialYear && !id.spouse && vu.care && vu.wouldLive && vu.noOutsideTenant)],
   [grant (special && id.spouse)],
   [ok (v.specialYear && id.spouse && x.proofs.qualifiedLifetimeOrPre2024 && x.proofs.deathYearJan1Resident)],
   [ok (v.specialYear && id.spouse && id.connected && x.proofs.deathYearJan1Resident)],
   [grant (special && increased && id.spouse)],
   [grant (fallback && id.spouse)],
   [ok (v.limits.any (fun z => v.specialYear && x.vet.any (·.assessedCents ≤ 100*z.temporarySwitch)))],
   [ok (v.limits.any (fun z => v.specialYear && x.vet.any (·.annualHouseholdIncome > z.incomeCeiling)))],
   [ok (v.specialYear && id.spouse && vu.care && vu.wouldLive && vu.noOutsideTenant)],
   [ok (v.specialYear && id.spouse && x.proofs.survivorVeteranLivedThereAtDeath)],
   [ok v.specialYear],
   [ok (v.specialYear && id.blind)],
   [ok (v.specialYear && id.limb)],
   [ok (v.specialYear && id.total)],
   [ok (v.specialYear && (id.service || id.activeDeath))],
   [ok (v.specialYear && id.service)],
   [ok (v.specialYear && id.activeDeath)],
   [ok (v.specialYear && hasShare)],
   [title v.specialYear .couple],
   [title v.specialYear .separate],
   [title v.specialYear .outsideCoowner],
   [title v.specialYear .survivingCoowner],
   [title v.specialYear .cooperative],
   [ok (v.specialYear && x.proofs.specialDocumentation)],
   [ok (special && blocked)],
   [ok v.specialYear]]

def residenceBill218_2Rows (x : HomeExemptionFacts) : TradeRows :=
  let v := ownerTaxBill x
  let ok (b : Bool) := traceIf b "Applicable"
  let lived := v.ownerPresent
  let form (k : OwnerForm) := ok (lived && x.kind == k)
  let past (k : String) (n : Nat) := ok (v.pastPreserved && x.historic.any (fun z => (Relief.disasterData z.disaster).1 == k && emergencyRow z.disaster == n))

  [[ok x.home.isSome],
   [ok (x.home.any (fun z => Relief.owns z.title))],
   [ok x.home.isSome],
   [ok lived],
   [form .single],
   [form .multiple],
   [form .condominium],
   [form .cooperative],
   [past "218.2" 8],
   [centProjection v.assigned (·.shelter), centProjection v.assigned (·.land)]]

def residenceBill218_3Rows (x : HomeExemptionFacts) : TradeRows :=
  let v := ownerTaxBill x
  let ok (b : Bool) := traceIf b "Applicable"
  let lived := v.ownerPresent
  let form (k : OwnerForm) := ok (lived && x.kind == k)
  let past (k : String) (n : Nat) := ok (v.pastPreserved && x.historic.any (fun z => (Relief.disasterData z.disaster).1 == k && emergencyRow z.disaster == n))

  [[ok x.home.isSome],
   [ok (x.home.any (fun z => Relief.owns z.title))],
   [ok x.home.isSome],
   [ok lived],
   [form .single],
   [form .multiple],
   [form .condominium],
   [form .cooperative],
   [past "218.3" 8],
   [centProjection v.assigned (·.shelter), centProjection v.assigned (·.land)]]

def residenceBill218_4Rows (x : HomeExemptionFacts) : TradeRows :=
  let v := ownerTaxBill x
  let ok (b : Bool) := traceIf b "Applicable"
  let lived := v.ownerPresent
  let form (k : OwnerForm) := ok (lived && x.kind == k)
  let past (k : String) (n : Nat) := ok (v.pastPreserved && x.historic.any (fun z => (Relief.disasterData z.disaster).1 == k && emergencyRow z.disaster == n))

  [[ok x.home.isSome],
   [ok (x.home.any (fun z => Relief.owns z.title))],
   [ok x.home.isSome],
   [ok lived],
   [form .single],
   [form .multiple],
   [form .condominium],
   [form .cooperative],
   [past "218.4" 8],
   [past "218.4" 9],
   [past "218.4" 10],
   [past "218.4" 11],
   [centProjection v.assigned (·.shelter), centProjection v.assigned (·.land)]]

def residenceBill218_6Rows (x : HomeExemptionFacts) : TradeRows :=
  let v := ownerTaxBill x
  let ok (b : Bool) := traceIf b "Applicable"
  let lived := v.ownerPresent
  let form (k : OwnerForm) := ok (lived && x.kind == k)
  let past (k : String) (n : Nat) := ok (v.pastPreserved && x.historic.any (fun z => (Relief.disasterData z.disaster).1 == k && emergencyRow z.disaster == n))

  [[ok x.home.isSome],
   [ok (x.home.any (fun z => Relief.owns z.title))],
   [ok x.home.isSome],
   [ok lived],
   [form .single],
   [form .multiple],
   [form .condominium],
   [form .cooperative],
   [past "218.6" 8],
   [centProjection v.assigned (·.shelter), centProjection v.assigned (·.land)]]

def ownerTaxReliefCalcRule (k : String) (x : HomeExemptionFacts) : Option (Resolution OwnerTaxResult) := do
  guard (["CA:205@RTC205.19761092","CA:218@RTC218.20237811","CA:205.5@RTC205.5.20237731.5","CA:205.5@RTC205.5.20255493","CA:205.5.1@RTC205.5.1.20267271","CA:218.2@RTC218.2.20104494","CA:218.3@RTC218.3.20104615","CA:218.4@RTC218.4.20104474","CA:218.6@RTC218.6.201024"].contains k)
  let r ← applyOwnerTaxBill x
  return .onlyWhen true r r

theorem ownerTaxReliefCalc_exact (k : String) (x : HomeExemptionFacts) (r : OwnerTaxResult) :
    resolve (ownerTaxReliefCalcRule k) x = some r ↔ permits (ownerTaxReliefCalcRule k) x r :=
  prescribed_effect _ _ _

inductive OwnerTaxReliefQuestion where
  | residenceBill205 (facts : HomeExemptionFacts)
  | residenceBill218 (facts : HomeExemptionFacts)
  | residenceBill205_5A (facts : HomeExemptionFacts)
  | residenceBill205_5 (facts : HomeExemptionFacts)
  | residenceBill205_5_1 (facts : HomeExemptionFacts)
  | residenceBill218_2 (facts : HomeExemptionFacts)
  | residenceBill218_3 (facts : HomeExemptionFacts)
  | residenceBill218_4 (facts : HomeExemptionFacts)
  | residenceBill218_6 (facts : HomeExemptionFacts)
  deriving Repr, ToJson, FromJson

def ownerTaxReliefPlan : OwnerTaxReliefQuestion → Plan TradeEffect
  | .residenceBill205 x => ⟨"CA:205@RTC205.19761092",residenceBill205Rows x⟩
  | .residenceBill218 x => ⟨"CA:218@RTC218.20237811",residenceBill218Rows x⟩
  | .residenceBill205_5A x => ⟨"CA:205.5@RTC205.5.20237731.5",residenceBill205_5ARows x⟩
  | .residenceBill205_5 x => ⟨"CA:205.5@RTC205.5.20255493",residenceBill205_5Rows x⟩
  | .residenceBill205_5_1 x => ⟨"CA:205.5.1@RTC205.5.1.20267271",residenceBill205_5_1Rows x⟩
  | .residenceBill218_2 x => ⟨"CA:218.2@RTC218.2.20104494",residenceBill218_2Rows x⟩
  | .residenceBill218_3 x => ⟨"CA:218.3@RTC218.3.20104615",residenceBill218_3Rows x⟩
  | .residenceBill218_4 x => ⟨"CA:218.4@RTC218.4.20104474",residenceBill218_4Rows x⟩
  | .residenceBill218_6 x => ⟨"CA:218.6@RTC218.6.201024",residenceBill218_6Rows x⟩

abbrev ownerTaxReliefRule := readPlan ownerTaxReliefPlan
theorem ownerTaxRelief_cases (k : String) (x : OwnerTaxReliefQuestion) (v : Judgments TradeEffect) :
    resolve (ownerTaxReliefRule k) x = some v ↔ permits (ownerTaxReliefRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
