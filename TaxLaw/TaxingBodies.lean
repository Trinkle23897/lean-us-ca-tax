import TaxLaw.LocalMeasures
namespace TaxLaw.Levy
open SourceReading Procedure Merchants Lean
def power (name goal : String) (ppm : Nat) (first : Date) (last : Option Date) (disregard : Bool) : Power :=
  { issuer := name, statutoryPurpose := goal, maxPPM := ppm, earliestBallotHere := first,
    lastApprovalHere := last, excludedFromFutureCountExpressly := disregard }
-- Ballots dated before the stored amendment need the earlier text.
def a7286_01 : Power :=
  { power "County of Los Angeles" "Homelessness prevention/support or affordable housing, replace Measure H" 5000 ⟨2024,1,1⟩ (some ⟨2028,12,31⟩) true with repealsMeasureH := true }
def power7286_01 : Article "CA:7286.01" := ⟨grant a7286_01⟩

def repeal7286_02 : Article "CA:7286.02" := ⟨contingent ⟨2028,12,31⟩⟩

def a7286_03 : Power :=
  power "County of Los Angeles" "General or specific countywide programs" 5000 ⟨2026,6,1⟩ (some ⟨2031,12,31⟩) true
def power7286_03 : Article "CA:7286.03" := ⟨grant a7286_03⟩

def a7286_27 : Power :=
  power "City of Santa Fe Springs" "General or specific citywide programs" 10000 ⟨2018,1,1⟩ (some ⟨2022,12,31⟩) false
def power7286_27 : Article "CA:7286.27" := ⟨grant a7286_27⟩

def repeal7286_28 : Article "CA:7286.28" := ⟨contingent ⟨2022,12,31⟩⟩

def a7287_11 : Power :=
  power "City of Victorville" "General or specific" 10000 ⟨2024,9,29⟩ (some ⟨2029,1,1⟩) true
def power7287_11 : Article "CA:7287.11" := ⟨grant a7287_11⟩

def repeal7287_12 : Article "CA:7287.12" := ⟨contingent ⟨2029,1,1⟩⟩

def a7287_13 : Power :=
  power "City of Lancaster" "General or specific" 10000 ⟨2024,9,29⟩ (some ⟨2029,1,1⟩) true
def power7287_13 : Article "CA:7287.13" := ⟨grant a7287_13⟩

def repeal7287_14 : Article "CA:7287.14" := ⟨contingent ⟨2029,1,1⟩⟩

def a7287_15 : Power :=
  power "City of Palmdale" "General or specific" 10000 ⟨2024,9,29⟩ (some ⟨2029,1,1⟩) true
def power7287_15 : Article "CA:7287.15" := ⟨grant a7287_15⟩

def repeal7287_16 : Article "CA:7287.16" := ⟨contingent ⟨2029,1,1⟩⟩

def a7287_17 : Power :=
  power "City of Hercules" "General or specific" 10000 ⟨2026,8,17⟩ (some ⟨2031,12,31⟩) true
def power7287_17 : Article "CA:7287.17" := ⟨grant a7287_17⟩

def a7287_18 : Power :=
  power "County of Santa Barbara" "General or specific countywide programs" 5000 ⟨2026,8,17⟩ (some ⟨2031,12,31⟩) true
def power7287_18 : Article "CA:7287.18" := ⟨grant a7287_18⟩

def a7287_19 : Power :=
  power "City of Carpinteria" "General or specific" 2500 ⟨2026,8,17⟩ (some ⟨2031,12,31⟩) true
def power7287_19 : Article "CA:7287.19" := ⟨grant a7287_19⟩

def a7287_20 : Power :=
  power "City of Santa Maria" "General or specific" 5000 ⟨2026,8,17⟩ (some ⟨2031,12,31⟩) true
def power7287_20 : Article "CA:7287.20" := ⟨grant a7287_20⟩

def a7287_22 : Power :=
  power "County of Contra Costa" "General or specific" 6250 ⟨2026,6,1⟩ (some ⟨2031,12,31⟩) true
def power7287_22 : Article "CA:7287.22" := ⟨grant a7287_22⟩

def a7287_24 : Power :=
  power "City of Palo Alto" "General or specific" 5000 ⟨2026,8,17⟩ (some ⟨2031,12,31⟩) true
def power7287_24 : Article "CA:7287.24" := ⟨grant a7287_24⟩

def a7287_25 : Power :=
  power "City of Los Altos" "General or specific" 10000 ⟨2026,8,17⟩ (some ⟨2031,12,31⟩) true
def power7287_25 : Article "CA:7287.25" := ⟨grant a7287_25⟩

def a7287_26 : Power :=
  power "City of Santa Rosa" "General or specific" 5000 ⟨2026,8,17⟩ (some ⟨2031,12,31⟩) true
def power7287_26 : Article "CA:7287.26" := ⟨grant a7287_26⟩

def a7287_27 : Power :=
  power "City of Rohnert Park" "General or specific" 7500 ⟨2026,8,17⟩ (some ⟨2031,12,31⟩) true
def power7287_27 : Article "CA:7287.27" := ⟨grant a7287_27⟩

def a7287_28 : Power :=
  power "Town of Los Gatos" "General or specific" 5000 ⟨2026,8,17⟩ (some ⟨2031,12,31⟩) true
def power7287_28 : Article "CA:7287.28" := ⟨grant a7287_28⟩

def a7287_29 : Power :=
  power "City of Pacifica" "General or specific" 10000 ⟨2026,8,17⟩ (some ⟨2031,12,31⟩) true
def power7287_29 : Article "CA:7287.29" := ⟨grant a7287_29⟩

def a7287_30 : Power :=
  power "City of San Gabriel" "General or specific" 10000 ⟨2026,8,17⟩ (some ⟨2031,12,31⟩) true
def power7287_30 : Article "CA:7287.30" := ⟨grant a7287_30⟩

def a7287_31 : Power :=
  power "City of San Pablo" "General or specific" 5000 ⟨2026,8,17⟩ (some ⟨2031,12,31⟩) true
def power7287_31 : Article "CA:7287.31" := ⟨grant a7287_31⟩

def a7292_2 : Power :=
  power "County of Alameda" "General or specific countywide programs" 5000 ⟨2020,1,1⟩ (some ⟨2022,12,31⟩) true
def power7292_2 : Article "CA:7292.2" := ⟨grant a7292_2⟩

def repeal7292_3 : Article "CA:7292.3" := ⟨contingent ⟨2022,12,31⟩⟩

def a7292_4 : Power :=
  power "County of Santa Clara" "General or specific countywide programs" 6250 ⟨2024,1,1⟩ (some ⟨2028,12,31⟩) true
def power7292_4 : Article "CA:7292.4" := ⟨grant a7292_4⟩

def repeal7292_41 : Article "CA:7292.41" := ⟨contingent ⟨2028,12,31⟩⟩

def a7292_42 : Power :=
  power "City of Campbell" "General or specific" 5000 ⟨2024,9,28⟩ (some ⟨2029,1,1⟩) true
def power7292_42 : Article "CA:7292.42" := ⟨grant a7292_42⟩

def repeal7292_43 : Article "CA:7292.43" := ⟨contingent ⟨2029,1,1⟩⟩

def a7292_5 : Power :=
  { power "City of Alameda" "General" 25000 ⟨2017,1,1⟩ (some ⟨2025,1,1⟩) true with typeOfLimit := .combined, requiredSpecial := some false }
def power7292_5 : Article "CA:7292.5" := ⟨grant a7292_5⟩

def repeal7292_6 : Article "CA:7292.6" := ⟨contingent ⟨2025,1,1⟩⟩

def a7292_9_1 : Power :=
  power "City of Pinole" "General or specific" 5000 ⟨2024,9,28⟩ (some ⟨2029,1,1⟩) true
def power7292_9_1 : Article "CA:7292.9.1" := ⟨grant a7292_9_1⟩

def repeal7292_9_2 : Article "CA:7292.9.2" := ⟨contingent ⟨2029,1,1⟩⟩

def a7293 : Power :=
  { power "City of El Cerrito" "General" 5000 ⟨2014,11,4⟩ (some ⟨2022,1,1⟩) true with requiredSpecial := some false }
def power7293 : Article "CA:7293" := ⟨grant a7293⟩

def repeal7294 : Article "CA:7294" := ⟨contingent ⟨2022,1,1⟩⟩

def a7294_1 : Power :=
  power "County of Solano" "General or specific" 5000 ⟨2024,9,28⟩ (some ⟨2029,1,1⟩) true
def power7294_1 : Article "CA:7294.1" := ⟨grant a7294_1⟩

def repeal7294_2 : Article "CA:7294.2" := ⟨contingent ⟨2029,1,1⟩⟩

def a7294_3 : Power :=
  power "City within Solano County" "General or specific" 5000 ⟨2024,9,28⟩ (some ⟨2029,1,1⟩) true
def power7294_3 : Article "CA:7294.3" := ⟨grant a7294_3⟩

def repeal7294_4 : Article "CA:7294.4" := ⟨contingent ⟨2029,1,1⟩⟩

def a7294_5 : Power :=
  power "San Luis Obispo Council of Governments" "General or specific" 10000 ⟨2026,1,1⟩ (some ⟨2031,12,31⟩) true
def power7294_5 : Article "CA:7294.5" := ⟨grant a7294_5⟩

def a7294_7 : Power :=
  power "County of Santa Cruz" "General or specific countywide programs" 5000 ⟨2026,8,17⟩ (some ⟨2030,12,31⟩) true
def power7294_7 : Article "CA:7294.7" := ⟨grant a7294_7⟩

def a7295 : Power :=
  { power "County of San Mateo" "Bay Area Act countywide transportation" 5000 ⟨2018,1,1⟩ (some ⟨2026,1,1⟩) false with disallowedAfter103350b := true }
def power7295 : Article "CA:7295" := ⟨grant a7295⟩

def repeal7296 : Article "CA:7296" := ⟨contingent ⟨2026,1,1⟩⟩

def a7297 : Power :=
  power "Transportation Agency for Monterey County" "Countywide transportation" 3750 ⟨2016,1,1⟩ (some ⟨2026,1,1⟩) false
def power7297 : Article "CA:7297" := ⟨grant a7297⟩

def repeal7298 : Article "CA:7298" := ⟨contingent ⟨2026,1,1⟩⟩

def a7299 : Power :=
  power "City of Berkeley" "General or specific" 5000 ⟨2019,1,1⟩ none false
def power7299 : Article "CA:7299" := ⟨grant a7299⟩

def a7300 : Power :=
  power "County of Ventura" "Countywide transportation" 5000 ⟨2024,1,1⟩ (some ⟨2027,1,1⟩) true
def power7300 : Article "CA:7300" := ⟨grant a7300⟩

def repeal7300_1 : Article "CA:7300.1" := ⟨contingent ⟨2027,1,1⟩⟩

def a7300_3 : Power :=
  power "Humboldt County Board of Supervisors" "Countywide transportation programs and general services" 10000 ⟨2024,1,1⟩ (some ⟨2027,1,1⟩) true
def power7300_3 : Article "CA:7300.3" := ⟨grant a7300_3⟩

def repeal7300_4 : Article "CA:7300.4" := ⟨contingent ⟨2027,1,1⟩⟩

def a7300_5 : Power :=
  { power "Monterey-Salinas Transit District" "PUC 106060 transportation services" 2500 ⟨2026,1,1⟩ (some ⟨2035,1,1⟩) true with twoThirds := true }
def power7300_5 : Article "CA:7300.5" := ⟨grant a7300_5⟩

def repeal7300_6 : Article "CA:7300.6" := ⟨contingent ⟨2035,1,1⟩⟩
end TaxLaw.Levy
