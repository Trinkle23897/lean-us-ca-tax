import TaxLaw.PublicDebt
namespace TaxLaw.StateProcedureLaw

-- FTB Chief Counsel Ruling 2005-0006 and CDTFA Audit Manual 0505.05.
-- Day 60 after the ordinary close was Memorial Day. The agencies used
-- May 31 for completion. Other authorized periods use nominal dates.
def amnestyFollowup (programClose : California.Date) : California.Date :=
  if programClose.stamp == 20050331 then ⟨2005,5,31⟩
  else California.Statute.plusDays 60 programClose
end TaxLaw.StateProcedureLaw
