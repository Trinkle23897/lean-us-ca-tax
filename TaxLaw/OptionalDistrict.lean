import TaxLaw.OptionalSalesData
import California.Sales
namespace TaxLaw.OptionalSales
open Lean
/-! p. 18. The applicable taxing jurisdiction is an external fact.
    A misspelling in a named exception cannot select the residual row.
    "other" requires affirmative verification of the residual clause. -/
inductive Group where
  | allTaxingLocalities
  | named (name : String)
  | verifiedOther
  deriving DecidableEq,Repr,FromJson,ToJson

def statewideLocal : State → Option Local
  | .AL | .AZ | .AR | .KS | .MO | .NC | .TN | .UT => some .B
  | .VA => some .A
  | .AK => some .C
  | _ => none

def other : State → Option Local
  | .CO | .IL | .LA => some .A
  | .GA | .SC => some .B
  | .NY => some .D
  | _ => none

def named : State → List (Local × List String)
  | .CO => [
    (.A,["Adams County","Boulder County","Centennial","Colorado Springs","Denver City","El Paso County",
         "Larimer County","Pueblo City","Pueblo County"]),
    (.B,["Arapahoe County","Arvada","Aurora","Boulder","Fort Collins","Greeley","Jefferson County",
         "Lakewood","Longmont","Thornton","Westminster"])]
  | .GA => [(.A,["DeKalb County (excluding Atlanta)"]),(.B,["Atlanta"])]
  | .IL => [
    (.A,["Arlington Heights","Bloomington","Champaign","Chicago","Cicero","Decatur","Evanston",
          "Palatine","Peoria","Schaumburg","Skokie","Springfield"]),
    (.B,["Aurora","Elgin","Joliet","Waukegan"])]
  | .LA => [
    (.B,["East Baton Rouge Parish"]),
    (.C,(["Ascension","Bossier","Caddo","Calcasieu","Iberia","Jefferson","Lafayette","Lafourche",
          "Livingston","Orleans","Ouachita","Rapides","St. Bernard","St. Landry","St. Tammany",
          "Tangipahoa","Terrebonne"].map (· ++ " Parish")))]
  | .MS => [(.A,["Tupelo"]),(.C,["Jackson"])]
  | .NY => [
    (.A, (["Chautauqua","Chenango","Columbia","Delaware","Dutchess","Greene","Hamilton",
           "Tioga"].map (· ++ " County")) ++ ["New York City","Norwich (Chenango County)"]),
    (.B, (["Albany","Allegany","Broome","Cattaraugus","Cayuga","Chemung","Clinton","Cortland","Erie",
           "Essex","Franklin","Fulton","Genesee","Herkimer","Jefferson","Lewis","Livingston",
           "Madison","Monroe","Montgomery","Nassau","Niagara","Oneida","Onondaga","Ontario","Orange",
           "Orleans","Oswego","Otsego","Putnam","Rensselaer","Rockland","St. Lawrence","Saratoga",
           "Schenectady","Schoharie","Schuyler","Seneca","Steuben","Suffolk","Sullivan","Tompkins",
           "Ulster","Warren","Washington","Wayne","Westchester","Wyoming","Yates"].map (· ++ " County"))
          ++ ["Auburn","Glens Falls","Gloversville","Ithaca","Johnstown","Mount Vernon","New Rochelle",
              "Ogdensburg","Olean","Oneida (Madison County)","Oswego","Rome","Salamanca","Saratoga Springs",
              "Utica","White Plains","Yonkers"])]
  | .SC => [
    (.A,(["Allendale","Bamberg","Barnwell","Calhoun","Charleston","Cherokee","Chester","Chesterfield",
          "Colleton","Darlington","Dillon","Edgefield","Florence","Jasper","Kershaw","Lancaster",
          "Laurens","Lee","Marion","Marlboro","McCormick","Saluda","Williamsburg"].map (· ++ " County"))),
    (.B,(["Abbeville","Aiken","Anderson","Berkeley","Clarendon","Dorchester","Fairfield","Greenwood",
          "Hampton","Horry","Lexington","Newberry","Orangeburg","Pickens","Richland","Spartanburg",
          "Union","York"].map (· ++ " County")) ++ ["Myrtle Beach"]),
    (.C,["Sumter County"])]
  | _ => []

def forms (s : State) (n : String) := ((named s).filter (fun g => g.2.contains n)).map Prod.fst

def group (s : State) : Group → Option Local
  | .allTaxingLocalities => statewideLocal s
  | .verifiedOther => other s
  | .named n => California.Code.unique? (forms s n)

theorem named_only (s : State) (n : String) (l : Local) :
    group s (.named n) = some l ↔ forms s n = [l] := by
  unfold group California.Code.unique?
  split <;> grind

theorem mississippi_and_georgia :
    group .MS .verifiedOther = none ∧ group .MS (.named "Tupelo") = some .A ∧
    group .GA (.named "Atlanta") = some .B ∧
    group .GA (.named "DeKalb County (excluding Atlanta)") = some .A := by decide +kernel
end TaxLaw.OptionalSales
