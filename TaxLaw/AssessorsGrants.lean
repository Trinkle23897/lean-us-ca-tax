import TaxLaw.FundChange
namespace TaxLaw.Allot
open SourceReading Procedure Merchants Lean
def limits : List (String × Nat) :=
 [("Alameda",2152429),("Alpine",3124),("Amador",80865),("Butte",381956),
  ("Calaveras",109897),("Colusa",53957),("Contra Costa",2022088),("Del Norte",36203),
  ("El Dorado",302795),("Fresno",1165249),("Glenn",59197),("Humboldt",210806),
  ("Imperial",231673),("Inyo",100080),("Kern",1211318),("Kings",138653),
  ("Lake",117376),("Lassen",54699),("Los Angeles",13451670),("Madera",212991),
  ("Marin",790490),("Mariposa",46476),("Mendocino",160435),("Merced",298004),
  ("Modoc",24022),("Mono",47778),("Monterey",795819),("Napa",366020),
  ("Nevada",234292),("Orange",6826325),("Placer",628047),("Plumas",80606),
  ("Riverside",2358068),("Sacramento",1554245),("San Benito",90408),("San Bernardino",2139938),
  ("San Diego",5413943),("San Francisco",1013332),("San Joaquin",818686),("San Luis Obispo",736288),
  ("San Mateo",2220001),("Santa Barbara",926817),("Santa Clara",4213639),("Santa Cruz",565328),
  ("Shasta",342399),("Sierra",7383),("Siskiyou",91164),("Solano",469207),
  ("Sonoma",1035049),("Stanislaus",866155),("Sutter",147436),("Tehama",97222),
  ("Trinity",24913),("Tulare",501907),("Tuolumne",126067),("Ventura",1477789),
  ("Yolo",278309),("Yuba",88968)]
theorem stated_total : (limits.map Prod.snd).sum = 60000001 := by decide
structure OfficeAward where
  approvedResolutionRecommendationAndParticipation : Bool
  fiscalStart : Nat
  participatingCounties : List String
  name : String
  budget : Nat
  receivedByAssessor : Nat
  approvedSingleRenewal : Bool
def oldApplication (a b : Nat) (r : OfficeAward) :=
  r.approvedResolutionRecommendationAndParticipation && r.participatingCounties.contains r.name &&
  (limits.lookup r.name).isSome && a ≤ r.fiscalStart && r.fiscalStart ≤ b
def assessorLoan : Article "CA:95.31" :=
  ⟨direct (oldApplication 1995 2001) (fun a => (limits.lookup a.name,
    California.Date.mk (a.fiscalStart + if a.approvedSingleRenewal then 3 else 2) 6 30))⟩
def assessorGrants : Article "CA:95.35" :=
  ⟨direct (oldApplication 2002 2006) (fun a =>
    let eligibleSum := ((limits.filter (fun z => a.participatingCounties.contains z.1)).map Prod.snd).sum
    (limits.lookup a.name).map (fun v => (v,v-a.receivedByAssessor,(a.budget-60000000)*v,eligibleSum)))⟩
structure Match where
  approvedSupplementOnly : Bool
  receipt : Nat
  countyMatch : Nat
  fiscalStart : Nat
  appropriation : Nat
  refundOrderDate : Option Date
def costShare : Article "CA:95.5" :=
  ⟨direct (fun r : Match => r.approvedSupplementOnly && r.fiscalStart ≥ 2014 && r.fiscalStart ≤ 2016 &&
    r.appropriation > 0)
    (fun r => decide (r.countyMatch ≥ r.receipt))⟩
def lesserMatch : Article "CA:95.50" :=
  ⟨direct (fun r : Match => r.approvedSupplementOnly && r.fiscalStart ≥ 2018 && r.fiscalStart ≤ 2020 &&
    r.appropriation > 0)
    (fun r => (decide (100*r.receipt ≤ 15*r.appropriation),
      if r.countyMatch*2 < r.receipt then some (r.receipt,r.refundOrderDate.map (California.Statute.plusDays 30))
      else none))⟩
def authorityGrant : Article "CA:95.60" :=
  ⟨onFacts (fun authorityYearAppropriationPrior : Bool × Nat × Nat × Nat =>
      let (jpa,y,budget,prev) := authorityYearAppropriationPrior
      (jpa && y ≥ 2022 && y ≤ 2024 && budget>0,
       if jpa && y≥2023 && y≤2025 && prev>0 then some (California.Date.mk y 10 1) else none))⟩
end TaxLaw.Allot
