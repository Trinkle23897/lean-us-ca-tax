import TaxLaw.MarineYears
namespace TaxLaw.Insurers
open Lean SourceReading

def feasibility : Article "CA:12205" := ⟨Incentives.caObjective⟩
def insuranceHomes : Article "CA:12206" := ⟨Incentives.ownerCredit false⟩
def laterHomes : Article "CA:12206" := ⟨Incentives.ownerCredit true⟩

def campus (year contribution certified : Nat) :=
  if 2017 ≤ year && year < 2028 then min certified (contribution*50) else 0
def campusDuration (disallowedYears : Nat) := 6 + disallowedYears
def collegeFunds : Article "CA:12207" :=
  ⟨direct (fun _ => true) (fun p : Nat × Nat × Nat => (campus p.1 p.2.1 p.2.2,6,45,500000000))⟩

structure Pilot where
  originalOrRenewalUnderSpecifiedArticle : Bool
  uninsuredDriverOrOwnerAtFirstIssuance : Bool
  includedInOrdinaryBase : Nat
  deriving Repr, ToJson, FromJson
def pilot (p : Pilot) :=
  if p.originalOrRenewalUnderSpecifiedArticle && p.uninsuredDriverOrOwnerAtFirstIssuance then
    centTax p.includedInOrdinaryBase 235 else 0
def pilotCredit : Article "CA:12208" := ⟨direct (fun _ => true) pilot⟩
def limitedCredits (yr housing other : Nat) :=
  housing + if yr == 2020 || yr == 2021 then min other 500000000 else other
def historicalCredits : Article "CA:12209" :=
  ⟨direct (fun p : Nat × Nat × Nat => p.1 == 2020 || p.1 == 2021)
    (fun p => (limitedCredits p.1 p.2.1 p.2.2,
      "carry excess and extend blocked campus years; blocked pilot carries to exhaustion"))⟩

structure ReciprocalBurden where
  comparablePremiumTaxOfDomicileCents : Nat
  additionalDomicileFeesCents : Nat
  additionalCaliforniaFeesCents : Nat
  deriving Repr, ToJson, FromJson
def additionalTax (f : ReciprocalBurden) (caAnnualGrossCents caMarineCents : Nat) :=
  f.comparablePremiumTaxOfDomicileCents + f.additionalDomicileFeesCents -
    (caAnnualGrossCents+f.additionalCaliforniaFeesCents+caMarineCents)

theorem retaliation_cap (f : ReciprocalBurden) (g m : Nat) :
    additionalTax f g m + (g+f.additionalCaliforniaFeesCents+m) =
      max (f.comparablePremiumTaxOfDomicileCents+f.additionalDomicileFeesCents)
          (g+f.additionalCaliforniaFeesCents+m) ∧
    additionalTax f g m ≤ additionalTax f g 0 := by unfold additionalTax; omega

theorem award_ceiling (h n : Nat) : limitedCredits 2020 h n ≥ h ∧
    limitedCredits 2020 h n ≤ h+500000000 ∧ limitedCredits 2025 h n = h+n := by
  simp [limitedCredits,Nat.min_le_right]

structure StateBook where
  admitted : Carrier
  transactingHere : Bool
  premiums : List Collect
  lifeDepositOrdinaryRate : Option Deposit
  titleBusiness : Option (List TitleReceipt)
  marineHistory : Option Sea
  retaliatoryIfApplies : Option ReciprocalBurden
  housingCertifiedAvailableCents : Nat
  collegeDonation : Nat
  collegeCertifiedCents : Nat
  pilotProject : Option Pilot
  ordinaryScopeDeductionsAndCreditDocumentationChecked : Bool
  deriving Repr, ToJson, FromJson

structure StateBill where
  ordinaryDollars : Nat
  pensionDollars : Nat
  zeroRateDollars : Nat
  omittedPremiums : Int
  grossCents : Nat
  pilotCents : Nat
  collegeUsedCents : Nat
  housingUsedCents : Nat
  netAnnualCents : Nat
  additionalCents : Nat
  marineCents : Nat
  combinedCents : Nat
  deriving Repr, DecidableEq, ToJson

def calculateCA (q : StateBook) : Except String StateBill := do
  if !q.ordinaryScopeDeductionsAndCreditDocumentationChecked ||
      !generalTax q.admitted q.transactingHere ||
      (q.titleBusiness.isSome && (!q.premiums.isEmpty || q.lifeDepositOrdinaryRate.isSome ||
        q.marineHistory.isSome || q.pilotProject.isSome)) ||
      (q.premiums.any (fun c => c.isCaliforniaBusiness && c.policy.any ocean) && q.marineHistory.isNone) then
    throw "Require 2025 admitted insurer, one nonoverlapping premium or title base, all applicable ocean data, filing and credit records."
  let adjust := (q.lifeDepositOrdinaryRate.map fun d =>
    (accrued d : Int)-d.eligiblePreviouslyTaxedWithdrawnBeforePurchase).getD 0
  let ordinary := match q.titleBusiness with
    | some incomes => ((incomes.map titleTaxable).sum : Int)
    | none => receipts q.premiums (some 235) + adjust
  let pension := receipts q.premiums (some 50)
  let annuity := receipts q.premiums (some 0)
  if pension < 0 || annuity < 0 || (ordinary < 0 && pension > 0) ||
    q.pilotProject.any (fun p => p.includedInOrdinaryBase > ordinary.toNat) then
    throw "Check mixed negative rate classes and confirm pilot premiums are included in the ordinary base."
  let m ← match q.marineHistory with
    | none => pure 0
    | some h => do
      let t ← marineTax h
      if t.netTaxCents < 0 then throw "Prior-year marine credit exceeds current tax. Use the marine return separately."
      pure t.netTaxCents.toNat
  let g := generalCents ordinary.toNat pension.toNat
  let a := (q.pilotProject.map pilot).getD 0
  let c := min (g-a) (campus 2025 q.collegeDonation q.collegeCertifiedCents)
  let b := min (g-a-c) q.housingCertifiedAvailableCents
  let n := g-a-c-b
  let r := (q.retaliatoryIfApplies.map (fun f => additionalTax f g m)).getD 0
  return ⟨ordinary.toNat,pension.toNat,annuity.toNat,receipts q.premiums none,g,a,c,b,n,r,m,n+r+m⟩

def pcState (n : Nat) : StateBook :=
  let r : Collect := ⟨true,false,none,false,false,false,.other,n,0⟩
  ⟨.privateInsurer,true,[r],none,none,none,none,0,0,0,none,true⟩
def annuityBook (listed : Bool) (atReceipt := false) : StateBook :=
  let q := pcState 950000
  let p : Collect := ⟨true,false,none,false,false,true,if listed then .s408b else .other,300000,0⟩
  {q with premiums := q.premiums ++ [p,{p with qualifiedFundingAssetAnnuity130d := true,received := 150000}]
          lifeDepositOrdinaryRate := some ⟨atReceipt,false,false,150000,20000,40000,10000,0⟩}
def titleBook (plant : Bool) : StateBook :=
  let sales := [⟨true,.ordinary,1200000⟩,⟨true,if plant then .recordsOrPlant else .otherInvestment,100000⟩,
      ⟨true,.trustDepartmentOtherwiseTaxed,400000⟩,⟨true,.realtyRent,200000⟩]
  {pcState 0 with premiums := [], titleBusiness := some sales}
def localProject (renewal : Bool) (foreign := true) : StateBook :=
  {pcState 1000000 with
      retaliatoryIfApplies := if foreign then some ⟨2800000,93000,92800⟩ else none,
      collegeDonation := 4000, collegeCertifiedCents := 200000, pilotProject := some ⟨true,renewal,200000⟩}
end TaxLaw.Insurers
