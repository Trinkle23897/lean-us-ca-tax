import TaxLaw.NicotineSale
namespace TaxLaw.TobaccoLaw
open SourceReading Procedure Merchants Lean
inductive Role where
 | maker | paperTubeMaker | warehouse | importer | paperTubeImporter | processor | processedImporter
 deriving Repr,DecidableEq,ToJson,FromJson
def taxedTrade : Role → Bool
 | .maker | .paperTubeMaker | .warehouse => true
 | _ => false
def licensedTrade (t : Role) := !(t == .paperTubeMaker || t == .paperTubeImporter)
def yearDollars (adjustedPriorGroupReceiptsCents : Nat) :=
 if adjustedPriorGroupReceiptsCents < 50000000 then 500 else 1000
def periodMonths (d : Date) := if d.month ≥ 7 then 19-d.month else 7-d.month
structure Premises where
  /-- One taxable entity, including a partnership, at one location. Separate
     calls if pursuits begin on different dates. No special exemptions. -/
  assessment : Date
  pursuits : List Role
  adjustedPriorGroupReceiptsCents : Nat
  deriving Repr,ToJson,FromJson
structure LicenseTax where
  chargeable : Nat
  periodMonths : Nat
  dollarsTimes12 : Nat
  deriving Repr,ToJson,DecidableEq
def businesses (t : List Role) := (t.filter taxedTrade).eraseDups.length
def occupation (q : Premises) : Option LicenseTax :=
 if !q.assessment.valid2025 then none else
 let n := businesses q.pursuits
 let m := periodMonths q.assessment
 some ⟨n,m,m*n*yearDollars q.adjustedPriorGroupReceiptsCents⟩
theorem full_at_threshold (c : Nat) (h : 50000000 ≤ c) : yearDollars c = 1000 := by
 simp [yearDollars,Nat.not_lt.mpr h]
theorem month_bounds (d : Date) (l : 1≤d.month) (u : d.month≤12) :
 0 < periodMonths d ∧ periodMonths d ≤ 12 := by unfold periodMonths; split <;> omega
def partnerFees (r : Nat) : Premises :=
 ⟨⟨2025,10,31⟩,[.maker,.maker,.warehouse,.importer],r⟩

inductive Transfer where
 | other | betweenBonded | releasedToBondedManufacturer
 deriving DecidableEq
structure Succession where
  kind : Transfer
  validUnpaidTransfer5704 : Bool
  received : Bool
  released : Bool
def shifted (q : Succession) := q.validUnpaidTransfer5704 &&
 match q.kind with
 | .betweenBonded => q.received
 | .releasedToBondedManufacturer => q.released
 | .other => false
def parties (q : Succession) := (!shifted q,shifted q)
theorem transfer_relieves (q : Succession) : (parties q).2 = true ↔ (parties q).1 = false := by
 simp [parties]
structure LossClaim where
  eligibleAndProofAccepted : Bool
  ownWithdrawalFromMarket : Bool
  casualtyLossOtherThanTheftOrDestructionWhileHeld : Bool
  previouslyPaid : Bool
  validWithinSixMonths : Bool
  cents : Nat
def paidRelief (q : LossClaim) :=
 if q.eligibleAndProofAccepted && (q.ownWithdrawalFromMarket || q.casualtyLossOtherThanTheftOrDestructionWhileHeld)
 then if !q.previouslyPaid then (0,q.cents)
      else (if q.validWithinSixMonths then q.cents else 0,0)
 else (0,0)
theorem no_double_relief (q : LossClaim) : (paidRelief q).1 = 0 ∨ (paidRelief q).2 = 0 := by
 unfold paidRelief; split <;> simp; grind
def refusal (q : Role × Bool × Bool × Bool × Bool × Bool) :=
 let (t,inadequatePremises,belowMinimumActivity,listedGroundOfUnlikelyCompliance,coveredConviction,materialOmissionOrLie) := q
 licensedTrade t && (inadequatePremises || belowMinimumActivity || listedGroundOfUnlikelyCompliance ||
                      coveredConviction || materialOmissionOrLie)
def hearingOrder (p : Bool × Bool × Bool × Bool) :=
 let (hasPermit,reasonToBelieveOneOfSixGrounds,afterHearing,noCauseShown) := p
 let order := hasPermit && reasonToBelieveOneOfSixGrounds
 (order, order && afterHearing && noCauseShown)
def taxParties : Article "US:5703" :=
  ⟨onFacts parties⟩
def exceptions : Article "US:5704" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (manufacturer,ownEmployeeConsumption,experimental,withinRegQuantityAndConditions) := q
    manufacturer && (ownEmployeeConsumption || experimental) && withinRegQuantityAndConditions)⟩
def taxLoss : Article "US:5705" :=
  ⟨onFacts paidRelief⟩
def drawback : Article "US:5706" :=
  ⟨direct (fun p : Bool × Bool × Nat => p.1 && p.2.1)
    (fun (_shippedFromUS,_rulesAndProofSatisfied,taxPaidOnGoods) => taxPaidOnGoods)⟩
def bondBlocked : Article "US:5711" :=
  ⟨onFacts (fun x : Role × Bool => taxedTrade x.1 && !x.2)⟩
def grounds : Article "US:5712" :=
  ⟨onFacts refusal⟩
def enforcement : Article "US:5713" :=
  ⟨onFacts hearingOrder⟩
def inventoryUpcoming : Article "US:5721" :=
  ⟨onFacts (fun p : Role × Bool × Bool × Bool =>
    let (_,starting,ending,prescribedOccasion) := p
    starting || ending || prescribedOccasion)⟩
def reportStatus : Article "US:5722" :=
  ⟨direct (fun p : Role × Bool => p.2)
    (fun (_role,_prescribedTime) => "Submit prescribed return information for required period in required form.")⟩
def package : Article "US:5723" :=
  ⟨onFacts (fun p : Bool × Bool × Bool =>
    let (eligibleE,grantedByRegulation,lotteryOrIndecentDisplay) := p
    (!(eligibleE && grantedByRegulation),lotteryOrIndecentDisplay))⟩
def industryLevy : Article "US:5731" :=
  ⟨onFacts occupation⟩
def timeOfStart : Article "US:5732" :=
  ⟨onFacts occupation⟩
def perPlace : Article "US:5733" :=
  ⟨onFacts businesses⟩
def localRights : Article "US:5734" :=
  ⟨direct (fun occupationalTaxPaid : Bool => occupationalTaxPaid)
    (fun _ => "No exemption from local penalties or taxes and no authorization of conduct contrary to local law.")⟩
def businessRecords : Article "US:5741" :=
  ⟨onFacts (fun p : Role × Bool × Bool =>
    let (_,businessHours,internalRevenueOfficer) := p
    ("Keep prescribed records",businessHours && internalRevenueOfficer))⟩
end TaxLaw.TobaccoLaw
