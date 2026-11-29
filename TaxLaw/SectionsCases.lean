import TaxLaw.SharedAuthorities
namespace TaxLaw.SectionsCases
open Lean

inductive Task where
  | irsLetter (facts : Sections.Letter)
  | deemedFounder (facts : Sections.Founder)
  | withdrawCare (facts : Sections.StockGift)
  | filing8899 (facts : Sections.Patent)
  | donee8282 (facts : Sections.Resold)
  | farmRight (facts : Sections.Farm)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | irsLetter (r : Sections.Account)
  | deemedFounder (r : Sections.StockResult)
  | withdrawCare (r : Sections.GiftReturn)
  | filing8899 (r : Sections.Statement8899)
  | donee8282 (r : Sections.Filing8282)
  | farmRight (r : Sections.Fields)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .irsLetter q => toJson q
    | .deemedFounder q => toJson q
    | .withdrawCare q => toJson q
    | .filing8899 q => toJson q
    | .donee8282 q => toJson q
    | .farmRight q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .irsLetter x => return .irsLetter (← Sections.wageBill x)
  | .deemedFounder x => return .deemedFounder (← Sections.constructiveSale x)
  | .withdrawCare x => return .withdrawCare (← Sections.giftReturn x)
  | .filing8899 x => return .filing8899 (← Sections.patentStatement x)
  | .donee8282 x => return .donee8282 (← Sections.disposedNow x)
  | .farmRight x => return .farmRight (← Sections.farming x)
end TaxLaw.SectionsCases
