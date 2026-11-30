import TaxLaw.CountyDisasterAccounts
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw

def aidDefinitionRow (a : Weather.Aid) (actual : Bool) (x : DisasterAccount) : List (Norm Effect) :=
  let met := x.groups.any (fun g => g.losses.any (fun r => basicStateAidSchool r.recipient))
  [clause met False (.instruction "Include basic-only Article IX school districts without an Education Code section 42238(h) state apportionment."),
   clause (a.estimateSection == "196.4" && !actual) False (.instruction "Apply the January 1, 2013 text of section 42238(h) in defining a basic state aid district.")]
def certifyGrantRow (a : Weather.Aid) (tag : Option String) (x : DisasterAccount) : List (Norm Effect) :=
  let eligible := affectedByGrant a tag x
  [clause eligible False (.instruction "The auditor must certify this estimate of eligible secured and supplemental roll loss to the Director of Finance."),
   clause eligible False (.cents (rollLossForGrant a tag x false)),
   clause eligible False (.deadline (scheduleDate a.estimateBy)),
   clause (eligible && (a.estimateSection == "195.101" || a.estimateSection == "196.4")) False
     (.instruction "Make the certification during the fiscal year ending on the stated deadline."),
   clause (eligible && a.estimateSection == "195.104" && tag == some "wildfire-start") False
     (.review "Section 195.104(b) specifies FY 2005–06 for the July 9, 2006 wildfires. Verify the historical roll attribution.") ]
def specialGrantYear (a : Weather.Aid) :=
  a.estimateSection == "195.128" || a.estimateSection == "195.131"
def countySettlementAmounts (a : Weather.Aid) (tag : Option String) (x : DisasterAccount) : Nat × Nat :=
  let paid := if tag == some "Painted-Cave" then x.separatePaintedCaveAllocationCents else x.controllerAllocatedCents
  let loss := rollLossForGrant a tag x true
  let excessBase := if specialGrantYear a then rollLossForGrant a tag x true (some 2007) else loss
  (paid-loss,excessBase-paid)
def settleGrantRow (a : Weather.Aid) (tag : Option String) (x : DisasterAccount) : List (Norm Effect) :=
  let eligible := affectedByGrant a tag x
  let (remit,additional) := countySettlementAmounts a tag x
  [clause eligible False (.deadline (scheduleDate a.reconcileBy)),
   clause eligible False (.instruction "The county computes the balance and remits any excess advance to the Controller for the General Fund."),
   clause eligible False (.cents remit),
   clause (eligible && additional > 0) False (.instruction "The Controller allocates the amount of eligible loss in excess of the advance to the county."),
   clause (eligible && additional > 0) False (.cents additional),
   clause (eligible && specialGrantYear a) False (.review "Check conflicting roll years before any transfer. Remittance uses FY 2008–09 losses in the estimate section. Additional allocation uses the preceding FY 2007–08 specified at June 2009."),
   clause (eligible && a.estimateSection == "195.104" && affectedByGrant a (some "wildfire-start") x) False
     (.review "Check FY 2005–06 attribution for the July 2006 San Bernardino fire.") ]
def historicalRevenueRows (src : String) (a : Weather.Aid) (actual : Bool)
    (x : DisasterAccount) : Plan Effect :=
  let item := if actual then settleGrantRow else certifyGrantRow
  let school := aidDefinitionRow a actual x
  if a.estimateSection == "196.4" then
    ⟨src,[item a (some "Oakland-Berkeley") x,item a (some "Painted-Cave") x,school]⟩
  else if !actual && a.estimateSection == "195.104" then
    ⟨src,[item a (some "flooding-rain") x,item a (some "wildfire-start") x,school]⟩
  else ⟨src,[item a none x,school]⟩

def exampleHazard : String → HistoricalHazard
  | "flooding-rain" | "rain-start" => .severeRain
  | "wildfire-start" | "wildfire" => .wildfire
  | "freeze-start" => .freeze
  | "Zaca-start" => .zaca
  | "wind-start" => .strongWinds
  | "winter-storm-start" => .winterStorm
  | "explosion-fire" => .explosionAndFire
  | "earthquake" => .quake
  | "Oakland-Berkeley" => .oaklandBerkeley
  | "Painted-Cave" => .paintedCave
  | _ => .other
def disasterGrantExample (a : Weather.Aid) : DisasterAccount :=
  match a.eligible.head? with
  | none => ⟨"",[],0,0⟩
  | some w =>
    let county := w.places.head?.getD "Alameda"
    let day := scheduleDate w.fromStamp
    let hazard := exampleHazard w.event
    let storm := hazard == .severeRain || hazard == .winterStorm
    let event : HistoricalEpisode :=
      ⟨declaredExample county day,day,hazard,storm,storm,storm,storm,storm,storm,storm⟩
    let r : DisasterRevenueEntry :=
      ⟨damagedHome county day,w.fiscalStart,true,true,.regularSecured,.other,6000,6500⟩
    let school := {r with roll := .supplemental, recipient := .school false true, estimatedCents := 500, actualCents := 400}
    ⟨county,[⟨event,[r,school,{school with recipient := .countyEducation}]⟩],6500,0⟩
theorem no_two_way_settlement (a : Weather.Aid) (tag : Option String) (x : DisasterAccount)
    (singleYear : specialGrantYear a = false) :
    (countySettlementAmounts a tag x).1 = 0 ∨ (countySettlementAmounts a tag x).2 = 0 := by
  simp only [countySettlementAmounts,singleYear,Bool.false_eq_true,ite_false]
  omega
theorem disaster_awards_by_county_and_beneficiary :
    let a := Weather.terms195_176
    let x := disasterGrantExample a
    affectedByGrant a none x ∧ rollLossForGrant a none x false = 6500 ∧
    countySettlementAmounts a none x = (0,400) ∧
    countySettlementAmounts a none {x with controllerAllocatedCents := 7000} = (100,0) ∧
    !affectedByGrant Weather.terms195_170 none x ∧
    Weather.fundable a (schoolRollPosting .communityCollege 100) = 100 ∧
    Weather.fundable Weather.terms196_4 (schoolRollPosting .communityCollege 100) = 0 := by decide +kernel
end TaxLaw.StateProcedureLaw
