import California.Clauses.Group00
import California.Clauses.Group01
import California.Clauses.Group02
import California.Clauses.Group03
import California.Clauses.Group04
import California.Clauses.Group05
import California.Clauses.Group06
import California.Clauses.Group07
import California.Clauses.Group08
import California.Clauses.Group09
import California.Clauses.Group10
import California.Clauses.Group11
import California.Clauses.Group12
import California.Clauses.Group13
import California.Clauses.Group14
import California.Clauses.Group15
import California.Clauses.Group16
import California.Clauses.Group17
import California.Clauses.Group18

namespace California.Statute
open Code
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def clauses := g0 ++ g200 ++ g400 ++ g600 ++ g800 ++ g1000 ++ g1200 ++ g1400 ++ g1600 ++ g1800 ++ g2000 ++ g2200 ++ g2400 ++ g2600 ++ g2800 ++ g3000 ++ g3200 ++ g3400 ++ g3600
theorem clause_count : clauses.length = 3733 := by
  simp only [clauses, List.length_append]
  rfl
end California.Statute
