import TaxLaw.SurchargeSecurity
import TaxLaw.FuelEnforcement
import TaxLaw.CumulativeExtraction

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open California (Date)

structure NoticeOfFuelPenalty where
  convictedUnder : Nat
  willful8405ActOrAttempt : Bool
  courtFoundCoveredThousandthsOfGallons : Nat
  additionalOrderedCents : Nat
  prosecutionCostsCents : Nat
  reasonableCountyCostsCents : Nat
  legislatureAppropriatedRemainder : Bool
  deriving Repr, ToJson, FromJson

def assessmentMaximum (f : NoticeOfFuelPenalty) :=
  100*FuelSale.maxExtra f.courtFoundCoveredThousandthsOfGallons
def agencyProceeds (f : NoticeOfFuelPenalty) := min f.additionalOrderedCents f.prosecutionCostsCents
def countyProceeds (f : NoticeOfFuelPenalty) :=
  min (f.additionalOrderedCents - agencyProceeds f) f.reasonableCountyCostsCents
def fuelAccount (f : NoticeOfFuelPenalty) :=
  f.additionalOrderedCents - agencyProceeds f - countyProceeds f

theorem all_fuel_proceeds (f : NoticeOfFuelPenalty) :
    agencyProceeds f + countyProceeds f + fuelAccount f = f.additionalOrderedCents := by
  unfold fuelAccount countyProceeds agencyProceeds
  omega
def fuelCeilingLine (k : Nat) (f : NoticeOfFuelPenalty) : EstimateLine :=
  let a := k == f.convictedUnder
  let maximum := assessmentMaximum f
  installmentLine a maximum ++ installmentLine (a && f.additionalOrderedCents ≤ maximum) f.additionalOrderedCents ++
    missingEstimate (a && f.additionalOrderedCents > maximum) "Court amount exceeds the additional penalty ceiling."
def fuelDistributionLine (k : Nat) (f : NoticeOfFuelPenalty) : EstimateLine :=
  let ok := k == f.convictedUnder && f.additionalOrderedCents ≤ assessmentMaximum f
  taxLine ok "Send to the county treasurer where the action was brought. Allocate to prosecution, county costs and the fuel account in order." ++
    installmentLine ok (agencyProceeds f) ++ installmentLine ok (countyProceeds f) ++
    installmentLine ok (fuelAccount f) ++
    taxLine (ok && f.legislatureAppropriatedRemainder) "Available for the board's enforcement costs."
def motorPenalty (x : NoticeOfFuelPenalty) : List EstimateLine :=
  [taxLine x.willful8405ActOrAttempt "Misdemeanor. Court may impose a fine of $5,000 to $20,000, imprisonment or both." ++
     fuelCeilingLine 8405 x,
   fuelDistributionLine 8405 x]
def dieselPenalty (k : Nat) (x : NoticeOfFuelPenalty) : List EstimateLine :=
  [fuelCeilingLine k x ++ fuelDistributionLine k x]

structure FuelAccountRecovery where
  due : Date
  worthlessAndChargedOffForIncomeTax : Bool
  correspondingCentsPaid : Nat
  recoveredMilligallons : Nat
  applicableCentsPerGallon : Nat
  delinquentDays : Nat
  reportsRequired : Bool
  deriving Repr, ToJson, FromJson
def impairedFuelAccount (p : FuelAccountRecovery) : List EstimateLine :=
  let a := p.due.valid && p.due.stamp > 19580701 && p.worthlessAndChargedOffForIncomeTax
  let later := a && p.recoveredMilligallons > 0
  [taxLine a "Vendor relieved from collection liability on written-off accounts." ++
   installmentLine a p.correspondingCentsPaid ++
   taxLine later "Include represented gallons and pay the tax with the first return after collection." ++
   [clause later False (.fractionalDollars (p.recoveredMilligallons*p.applicableCentsPerGallon) 100000)] ++
   taxLine (p.reportsRequired && p.delinquentDays ≥ 90) "Include in the periodic delinquent account report."]

inductive Selector where
  | governor | senateRules | assemblySpeaker
  deriving Repr, DecidableEq, ToJson, FromJson
inductive Expert where
  | environmentalJustice | economicDevelopment | restoration | vocationalTraining
  deriving Repr, DecidableEq, ToJson, FromJson
structure PublicMember where
  memberId : Nat
  residentInExtractionCommunity : Bool
  appointedBy : Selector
  expertise : List Expert
  termInMonths : Nat
  deriving Repr, ToJson, FromJson
structure LithiumCommittee where
  publicMembers : List PublicMember
  firstRevenue : Option Date
  meetings : List Date
  deriving Repr, ToJson, FromJson
def appointments (q : LithiumCommittee) (office : Selector) :=
  q.publicMembers.filter (fun x => x.appointedBy == office && x.residentInExtractionCommunity)
def distinctExpertise (ms : List PublicMember) (a b : Expert) :=
  ms.length == 2 && ms.any (fun m => m.expertise.contains a &&
    ms.any (fun n => n.memberId != m.memberId && n.expertise.contains b))
def quarterStarting (d : Date) : Date := ⟨d.year,3*((d.month-1)/3)+1,1⟩
def firstLithiumQuarter (q : LithiumCommittee) : Option Date := do
  let d ← q.firstRevenue
  guard d.valid
  return SalesAct.nextQuarter d
def firstLithiumMeeting (q : LithiumCommittee) :=
  (firstLithiumQuarter q).any fun d =>
    q.meetings.any (fun v => v.valid && quarterStarting v == d) &&
    q.meetings.all (fun v => v.valid && v.stamp ≥ d.stamp)
def committeeLines (q : LithiumCommittee) : List EstimateLine :=
  let governor := (appointments q .governor).length == 3
  let senate := distinctExpertise (appointments q .senateRules) .environmentalJustice .economicDevelopment
  let speaker := distinctExpertise (appointments q .assemblySpeaker) .restoration .vocationalTraining
  let people := q.publicMembers
  let board := governor && senate && speaker && people.length == 7 && (people.map (·.memberId)).eraseDups.length == 7
  let quarter := firstLithiumQuarter q
  let dates := q.meetings
  let once := dates.all Date.valid && (dates.map quarterStarting).eraseDups.length == dates.length
  [taxLine true "Committee oversees allocations under §47100 and Fish and Game Code §2951 and recommends community engagement and benefits.",
   taxLine board "Required composition is met.",
   taxLine governor "Three local members appointed by the Governor.",
   taxLine senate "Two local Senate Rules appointees with distinct required expertise.",
   taxLine speaker "Two local Speaker appointees with distinct required expertise.",
   taxLine (!people.isEmpty && people.all (fun m => m.termInMonths == 24)) "Two-year terms at the pleasure of the appointing power.",
   baseLine true 0,
   taxLine (!dates.isEmpty) "Meetings are subject to the Bagley-Keene Open Meeting Act.",
   taxLine once "Schedule respects the one-meeting-per-quarter maximum.",
   quarterDate quarter.isSome (quarter.getD ⟨0,0,0⟩) ++
    taxLine (firstLithiumMeeting q) "First meeting in the quarter following the first receipts.",
   taxLine true "Committee collects and analyzes information for the §47115 report.",
   taxLine true "Limit the department's duties to the two enumerated functions.",
   taxLine true "Department supports the meetings.",
   taxLine true "Department compiles the committee report."]

def oneFuelPenalty (k : Nat) : NoticeOfFuelPenalty := ⟨k,k==8405,1001,400,130,200,true⟩
def oversightMembers : LithiumCommittee :=
  ⟨[⟨11,true,.governor,[],24⟩,⟨12,true,.governor,[],24⟩,⟨13,true,.governor,[],24⟩,
    ⟨15,true,.senateRules,[.environmentalJustice],24⟩,⟨16,true,.senateRules,[.economicDevelopment],24⟩,
    ⟨17,true,.assemblySpeaker,[.restoration],24⟩,⟨18,true,.assemblySpeaker,[.vocationalTraining],24⟩],
   some ⟨2025,12,31⟩,[⟨2026,3,31⟩,⟨2026,4,1⟩]⟩

theorem two_quarters_and_one_milligallon :
    firstLithiumMeeting oversightMembers = true ∧
    firstLithiumMeeting {oversightMembers with meetings := [⟨2026,4,1⟩]} = false ∧
    assessmentMaximum (oneFuelPenalty 60706) = 400 ∧
    assessmentMaximum {oneFuelPenalty 60706 with courtFoundCoveredThousandthsOfGallons := 1000} = 200 :=
  by decide +kernel
end TaxLaw.IncomeDeductionsLaw
