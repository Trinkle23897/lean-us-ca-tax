import TaxLaw.SpecialDistrictExceptions
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
def limit7286x01 : NamedGrant :=
  ⟨"7286.01",.named (.county "Los Angeles"),.housing,5000,true,true,true,
    ⟨2024,1,1⟩,none,some ⟨2028,12,31⟩⟩
def limit7286x03 : NamedGrant :=
  ⟨"7286.03",.named (.county "Los Angeles"),.areaWide,5000,false,false,true,
    ⟨2026,6,1⟩,none,some ⟨2031,12,31⟩⟩
def limit7286x27 : NamedGrant :=
  ⟨"7286.27",.named (.city "Santa Fe Springs" "Los Angeles"),.areaWide,10000,false,false,false,
    ⟨2018,1,1⟩,none,some ⟨2022,12,31⟩⟩
def limit7287x11 : NamedGrant :=
  ⟨"7287.11",.named (.city "Victorville" "San Bernardino"),.either,10000,true,false,true,
    ⟨2024,9,29⟩,none,some ⟨2029,1,1⟩⟩
def limit7287x13 : NamedGrant :=
  ⟨"7287.13",.named (.city "Lancaster" "Los Angeles"),.either,10000,true,false,true,
    ⟨2024,9,29⟩,none,some ⟨2029,1,1⟩⟩
def limit7287x15 : NamedGrant :=
  ⟨"7287.15",.named (.city "Palmdale" "Los Angeles"),.either,10000,true,false,true,
    ⟨2024,9,29⟩,none,some ⟨2029,1,1⟩⟩
def limit7287x17 : NamedGrant :=
  ⟨"7287.17",.named (.city "Hercules" "Contra Costa"),.either,10000,false,false,true,
    ⟨2026,8,17⟩,none,some ⟨2031,12,31⟩⟩
def limit7287x18 : NamedGrant :=
  ⟨"7287.18",.named (.county "Santa Barbara"),.areaWide,5000,false,false,true,
    ⟨2026,8,17⟩,none,some ⟨2031,12,31⟩⟩
def limit7287x19 : NamedGrant :=
  ⟨"7287.19",.named (.city "Carpinteria" "Santa Barbara"),.either,2500,false,false,true,
    ⟨2026,8,17⟩,none,some ⟨2031,12,31⟩⟩
def limit7287x20 : NamedGrant :=
  ⟨"7287.20",.named (.city "Santa Maria" "Santa Barbara"),.either,5000,false,false,true,
    ⟨2026,8,17⟩,none,some ⟨2031,12,31⟩⟩
def limit7287x22 : NamedGrant :=
  ⟨"7287.22",.named (.county "Contra Costa"),.either,6250,false,false,true,
    ⟨2026,6,1⟩,none,some ⟨2031,12,31⟩⟩
def limit7287x24 : NamedGrant :=
  ⟨"7287.24",.named (.city "Palo Alto" "Santa Clara"),.either,5000,false,false,true,
    ⟨2026,8,17⟩,none,some ⟨2031,12,31⟩⟩
def limit7287x25 : NamedGrant :=
  ⟨"7287.25",.named (.city "Los Altos" "Santa Clara"),.either,10000,false,false,true,
    ⟨2026,8,17⟩,none,some ⟨2031,12,31⟩⟩
def limit7287x26 : NamedGrant :=
  ⟨"7287.26",.named (.city "Santa Rosa" "Sonoma"),.either,5000,false,false,true,
    ⟨2026,8,17⟩,none,some ⟨2031,12,31⟩⟩
def limit7287x27 : NamedGrant :=
  ⟨"7287.27",.named (.city "Rohnert Park" "Sonoma"),.either,7500,false,false,true,
    ⟨2026,8,17⟩,none,some ⟨2031,12,31⟩⟩
def limit7287x28 : NamedGrant :=
  ⟨"7287.28",.named (.city "Los Gatos" "Santa Clara"),.either,5000,false,false,true,
    ⟨2026,8,17⟩,none,some ⟨2031,12,31⟩⟩
def limit7287x29 : NamedGrant :=
  ⟨"7287.29",.named (.city "Pacifica" "San Mateo"),.either,10000,false,false,true,
    ⟨2026,8,17⟩,none,some ⟨2031,12,31⟩⟩
def limit7287x30 : NamedGrant :=
  ⟨"7287.30",.named (.city "San Gabriel" "Los Angeles"),.either,10000,false,false,true,
    ⟨2026,8,17⟩,none,some ⟨2031,12,31⟩⟩
def limit7287x31 : NamedGrant :=
  ⟨"7287.31",.named (.city "San Pablo" "Contra Costa"),.either,5000,false,false,true,
    ⟨2026,8,17⟩,none,some ⟨2031,12,31⟩⟩
def limit7292x2 : NamedGrant :=
  ⟨"7292.2",.named (.county "Alameda"),.areaWide,5000,false,false,true,
    ⟨2020,1,1⟩,none,some ⟨2022,12,31⟩⟩
def limit7292x4 : NamedGrant :=
  ⟨"7292.4",.named (.county "Santa Clara"),.areaWide,6250,false,false,true,
    ⟨2024,1,1⟩,none,some ⟨2028,12,31⟩⟩
def limit7292x42 : NamedGrant :=
  ⟨"7292.42",.named (.city "Campbell" "Santa Clara"),.either,5000,true,true,true,
    ⟨2024,9,28⟩,none,some ⟨2029,1,1⟩⟩
def limit7292x5 : NamedGrant :=
  ⟨"7292.5",.named (.city "Alameda" "Alameda"),.general,5000,false,false,true,
    ⟨2017,1,2⟩,none,some ⟨2025,1,1⟩⟩
def limit7292x8 : NamedGrant :=
  ⟨"7292.8",.sonoma,.sonoma,10000,false,false,false,
    ⟨2018,11,6⟩,some ⟨2025,12,31⟩,none⟩
def limit7292x9x1 : NamedGrant :=
  ⟨"7292.9.1",.named (.city "Pinole" "Contra Costa"),.either,5000,true,true,true,
    ⟨2024,9,28⟩,none,some ⟨2029,1,1⟩⟩
def limit7293 : NamedGrant :=
  ⟨"7293",.named (.city "El Cerrito" "Contra Costa"),.general,5000,false,false,true,
    ⟨2014,11,4⟩,none,some ⟨2022,1,1⟩⟩
def limit7294x1 : NamedGrant :=
  ⟨"7294.1",.named (.county "Solano"),.either,5000,true,true,true,
    ⟨2024,9,28⟩,none,some ⟨2029,1,1⟩⟩
def limit7294x3 : NamedGrant :=
  ⟨"7294.3",.solanoCities,.either,5000,true,true,true,
    ⟨2024,9,28⟩,none,some ⟨2029,1,1⟩⟩
def limit7294x5 : NamedGrant :=
  ⟨"7294.5",.named (.authority "San Luis Obispo Council of Governments" "San Luis Obispo"),.sanLuisCouncil,10000,false,false,true,
    ⟨2026,1,1⟩,some ⟨2031,12,31⟩,none⟩
def limit7294x7 : NamedGrant :=
  ⟨"7294.7",.named (.county "Santa Cruz"),.areaWide,5000,false,false,true,
    ⟨2026,8,17⟩,none,some ⟨2030,12,31⟩⟩
def limit7295 : NamedGrant :=
  ⟨"7295",.named (.county "San Mateo"),.sanMateoTransport,5000,false,false,false,
    ⟨2018,1,1⟩,none,some ⟨2026,1,1⟩⟩
def limit7297 : NamedGrant :=
  ⟨"7297",.named (.authority "Transportation Agency for Monterey County" "Monterey"),.countyTransport,3750,false,false,false,
    ⟨2016,1,1⟩,none,some ⟨2026,1,1⟩⟩
def limit7299 : NamedGrant :=
  ⟨"7299",.named (.city "Berkeley" "Alameda"),.either,5000,false,false,false,
    ⟨2019,1,1⟩,none,none⟩
def limit7300 : NamedGrant :=
  ⟨"7300",.named (.county "Ventura"),.countyTransport,5000,false,false,true,
    ⟨2024,1,1⟩,none,some ⟨2027,1,1⟩⟩
def limit7300x3 : NamedGrant :=
  ⟨"7300.3",.named (.county "Humboldt"),.transportAndServices,10000,false,false,true,
    ⟨2024,1,1⟩,none,some ⟨2027,1,1⟩⟩
def limit7300x5 : NamedGrant :=
  ⟨"7300.5",.named (.authority "Monterey-Salinas Transit District" "Monterey"),.montereyServices,2500,false,false,true,
    ⟨2026,1,1⟩,none,some ⟨2035,1,1⟩⟩

def citizensMeasure (baseline : VoterAuthorizedException) : VoterAuthorizedException :=
  let m := baseline.measure
  let o := {m.ordinance with
    proposedByDistrictBody := false, qualifiedInitiative := true, applicableInitiativeVote := some .majority,
    qualifiedVotesCast := ⟨51,100⟩}
  {baseline with measure := {m with ordinance := o}}
theorem express_initiative_waivers :
    let vote : California.Date := ⟨2024,11,5⟩
    let campbell := citizensMeasure (localTaxExample limit7292x42 vote)
    let victorville := citizensMeasure (localTaxExample limit7287x11 vote)
    let housing := citizensMeasure (localTaxExample limit7286x01 vote)
    excludedLocalRate limit7292x42 campbell = 5000 ∧
    !localLevyPermitted limit7287x11 victorville ∧
    localLevyPermitted limit7286x01 housing ∧
    !localLevyPermitted limit7286x01 {housing with measure := {housing.measure with repealsMeasureHAtApproval := false}} :=
  by decide +kernel
theorem excess_limit_and_combination :
    let city := localTaxExample limit7292x5 ⟨2020,11,3⟩
    let o := {city.measure.ordinance with otherCountedPPM := [[15000]], ratePPM := 10000, useRatePPM := 10000}
    let sonoma := localTaxExample limit7292x8 ⟨2024,11,5⟩
    localLevyPermitted limit7292x5 {city with measure := {city.measure with ordinance := o}} ∧
    !rateUnderGrant limit7292x5 {city.measure with ordinance := {o with ratePPM := 11250}} ∧
    localLevyPermitted limit7292x8 sonoma ∧
    !localLevyPermitted limit7292x8 {sonoma with measure := {sonoma.measure with otherTaxesUnderSameGrant := [1250]}} :=
  by decide +kernel
theorem chapter_survival_and_local_approval :
    let early := (localTaxExample limit7294x3 ⟨2026,11,3⟩).measure
    let city := DistrictArea.city "Vallejo" "Solano"
    let other := {early with ordinance := {early.ordinance with district := city,electorate := city}}
    let late := localTaxExample limit7294x3 ⟨2030,11,5⟩
    let neighboringVote := {late with previousApprovals := [other]}
    survivedLocalRepeal limit7294x3 neighboringVote false = some true ∧
    !localLevyPermitted limit7294x3 neighboringVote ∧
    localLevyPermitted limit7294x3 {late with previousApprovals := [early]} ∧
    survivedLocalRepeal limit7294x3 {late with searchedAllApprovals := false} true = none ∧
    !localLevyPermitted limit7287x24 (localTaxExample limit7287x24 ⟨2024,11,5⟩) :=
  by decide +kernel


inductive DistrictSpecificCeilingsQuestion where
  | ca7286x01 (facts : VoterAuthorizedException)
  | ca7286x03 (facts : VoterAuthorizedException)
  | ca7286x27 (facts : VoterAuthorizedException)
  | ca7287x11 (facts : VoterAuthorizedException)
  | ca7287x13 (facts : VoterAuthorizedException)
  | ca7287x15 (facts : VoterAuthorizedException)
  | ca7287x17 (facts : VoterAuthorizedException)
  | ca7287x19 (facts : VoterAuthorizedException)
  | ca7287x20 (facts : VoterAuthorizedException)
  | ca7287x24 (facts : VoterAuthorizedException)
  | ca7287x25 (facts : VoterAuthorizedException)
  | ca7287x26 (facts : VoterAuthorizedException)
  | ca7287x27 (facts : VoterAuthorizedException)
  | ca7287x29 (facts : VoterAuthorizedException)
  | ca7287x30 (facts : VoterAuthorizedException)
  | ca7287x31 (facts : VoterAuthorizedException)
  | ca7287x18 (facts : VoterAuthorizedException)
  | ca7294x7 (facts : VoterAuthorizedException)
  | ca7287x22 (facts : VoterAuthorizedException)
  | ca7287x28 (facts : VoterAuthorizedException)
  | ca7292x2 (facts : VoterAuthorizedException)
  | ca7292x4 (facts : VoterAuthorizedException)
  | ca7292x42 (facts : VoterAuthorizedException)
  | ca7292x9x1 (facts : VoterAuthorizedException)
  | ca7292x5 (facts : VoterAuthorizedException)
  | ca7292x8 (facts : VoterAuthorizedException)
  | ca7293 (facts : VoterAuthorizedException)
  | ca7294x1 (facts : VoterAuthorizedException)
  | ca7294x3 (facts : VoterAuthorizedException)
  | ca7294x5 (facts : VoterAuthorizedException)
  | ca7295 (facts : VoterAuthorizedException)
  | ca7297 (facts : VoterAuthorizedException)
  | ca7299 (facts : VoterAuthorizedException)
  | ca7300 (facts : VoterAuthorizedException)
  | ca7300x3 (facts : VoterAuthorizedException)
  | ca7300x5 (facts : VoterAuthorizedException)
  | ca7286x02 (facts : VoterAuthorizedException)
  | ca7286x28 (facts : VoterAuthorizedException)
  | ca7287x12 (facts : VoterAuthorizedException)
  | ca7287x14 (facts : VoterAuthorizedException)
  | ca7287x16 (facts : VoterAuthorizedException)
  | ca7292x3 (facts : VoterAuthorizedException)
  | ca7292x41 (facts : VoterAuthorizedException)
  | ca7292x43 (facts : VoterAuthorizedException)
  | ca7292x9x2 (facts : VoterAuthorizedException)
  | ca7292x6 (facts : VoterAuthorizedException)
  | ca7294 (facts : VoterAuthorizedException)
  | ca7294x2 (facts : VoterAuthorizedException)
  | ca7294x4 (facts : VoterAuthorizedException)
  | ca7296 (facts : VoterAuthorizedException)
  | ca7298 (facts : VoterAuthorizedException)
  | ca7300x1 (facts : VoterAuthorizedException)
  | ca7300x4 (facts : VoterAuthorizedException)
  | ca7300x6 (facts : VoterAuthorizedException)
  deriving Repr, ToJson, FromJson

def districtSpecificCeilingsPlan : DistrictSpecificCeilingsQuestion → Plan Effect
  | .ca7286x01 x => localExceptionRows "7286.01" limit7286x01 false x
  | .ca7286x03 x => localExceptionRows "7286.03" limit7286x03 true x
  | .ca7286x27 x => localExceptionRows "7286.27" limit7286x27 false x
  | .ca7287x11 x => localExceptionRows "7287.11" limit7287x11 false x
  | .ca7287x13 x => localExceptionRows "7287.13" limit7287x13 false x
  | .ca7287x15 x => localExceptionRows "7287.15" limit7287x15 false x
  | .ca7287x17 x => localExceptionRows "7287.17" limit7287x17 true x
  | .ca7287x19 x => localExceptionRows "7287.19" limit7287x19 true x
  | .ca7287x20 x => localExceptionRows "7287.20" limit7287x20 true x
  | .ca7287x24 x => localExceptionRows "7287.24" limit7287x24 true x
  | .ca7287x25 x => localExceptionRows "7287.25" limit7287x25 true x
  | .ca7287x26 x => localExceptionRows "7287.26" limit7287x26 true x
  | .ca7287x27 x => localExceptionRows "7287.27" limit7287x27 true x
  | .ca7287x29 x => localExceptionRows "7287.29" limit7287x29 true x
  | .ca7287x30 x => localExceptionRows "7287.30" limit7287x30 true x
  | .ca7287x31 x => localExceptionRows "7287.31" limit7287x31 true x
  | .ca7287x18 x => localExceptionRows "7287.18" limit7287x18 true x
  | .ca7294x7 x => localExceptionRows "7294.7" limit7294x7 true x
  | .ca7287x22 x => localExceptionRows "7287.22" limit7287x22 true x
  | .ca7287x28 x => localExceptionRows "7287.28" limit7287x28 true x
  | .ca7292x2 x => localExceptionRows "7292.2" limit7292x2 false x
  | .ca7292x4 x => localExceptionRows "7292.4" limit7292x4 false x
  | .ca7292x42 x => localExceptionRows "7292.42" limit7292x42 false x
  | .ca7292x9x1 x => localExceptionRows "7292.9.1" limit7292x9x1 false x
  | .ca7292x5 x => localExceptionRows "7292.5" limit7292x5 false x
  | .ca7292x8 x => localExceptionRows "7292.8" limit7292x8 false x
  | .ca7293 x => localExceptionRows "7293" limit7293 false x
  | .ca7294x1 x => localExceptionRows "7294.1" limit7294x1 false x
  | .ca7294x3 x => localExceptionRows "7294.3" limit7294x3 false x
  | .ca7294x5 x => localExceptionRows "7294.5" limit7294x5 false x
  | .ca7295 x => localExceptionRows "7295" limit7295 false x
  | .ca7297 x => localExceptionRows "7297" limit7297 false x
  | .ca7299 x => localExceptionRows "7299" limit7299 false x
  | .ca7300 x => localExceptionRows "7300" limit7300 false x
  | .ca7300x3 x => localExceptionRows "7300.3" limit7300x3 false x
  | .ca7300x5 x => localExceptionRows "7300.5" limit7300x5 false x
  | .ca7286x02 x => localRepealRows "7286.02" limit7286x01 x
  | .ca7286x28 x => localRepealRows "7286.28" limit7286x27 x
  | .ca7287x12 x => localRepealRows "7287.12" limit7287x11 x
  | .ca7287x14 x => localRepealRows "7287.14" limit7287x13 x
  | .ca7287x16 x => localRepealRows "7287.16" limit7287x15 x
  | .ca7292x3 x => localRepealRows "7292.3" limit7292x2 x
  | .ca7292x41 x => localRepealRows "7292.41" limit7292x4 x
  | .ca7292x43 x => localRepealRows "7292.43" limit7292x42 x
  | .ca7292x9x2 x => localRepealRows "7292.9.2" limit7292x9x1 x
  | .ca7292x6 x => localRepealRows "7292.6" limit7292x5 x
  | .ca7294 x => localRepealRows "7294" limit7293 x
  | .ca7294x2 x => localRepealRows "7294.2" limit7294x1 x
  | .ca7294x4 x => localRepealRows "7294.4" limit7294x3 x
  | .ca7296 x => localRepealRows "7296" limit7295 x
  | .ca7298 x => localRepealRows "7298" limit7297 x
  | .ca7300x1 x => localRepealRows "7300.1" limit7300 x
  | .ca7300x4 x => localRepealRows "7300.4" limit7300x3 x
  | .ca7300x6 x => localRepealRows "7300.6" limit7300x5 x

abbrev districtSpecificCeilingsRule := readPlan districtSpecificCeilingsPlan
theorem districtSpecificCeilings_cases (key : String) (x : DistrictSpecificCeilingsQuestion) (v : Judgments Effect) :
    resolve (districtSpecificCeilingsRule key) x = some v ↔ permits (districtSpecificCeilingsRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
