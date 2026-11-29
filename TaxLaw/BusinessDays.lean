import California.Nominal

namespace TaxLaw
open California

/-- Zero-based count of civil days. Requires a valid date. -/
def civilDay (d : Date) :=
  let y := d.year - 1
  let leap := (California.Date.mk d.year 2 29).valid
  let correction := if d.month < 3 then 0 else if leap then 1 else 2
  365*y + y/4 + y/400 - y/100 + (367*d.month-362)/12 - correction + d.day-1

abbrev Home.ordinal := civilDay

def Secured.openDay (closed : List Date) (d : Date) :=
  d.valid && Home.ordinal d % 7 < 5 && !closed.contains d

-- Feed in the last authorized date (including any extension).
-- DC legal holidays and applicable statewide holidays are supplied.
-- Fails closed if no day is verified open in the next 31 days.
def Returns.following (last : Date) (closed : List Date) : Option Date :=
  if !last.valid then none else
    ((List.range 32).map (fun n => Statute.plusDays n last)).find? (Secured.openDay closed)

end TaxLaw
