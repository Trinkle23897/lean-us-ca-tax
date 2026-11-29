import California.Code

namespace California.Code

/-- Excess of ASCII opening parentheses. Quoted fragments of legislation
    can be intentionally unbalanced. This is not a test of legal validity. -/
def excess (s : String) : Int := (s.toList.count '(' : Int) - s.toList.count ')'

theorem excess_append (a b : String) : excess (a ++ b) = excess a + excess b := by
  unfold excess
  rw [String.toList_append, List.count_append, List.count_append]
  omega

def blockAt (pages : List Page) (addr : Nat × Nat) (idx : Nat) :=
  (locate pages addr).bind (fun v => (v.body[idx]?).map (fun b => (v.key.version, b.text)))

def Imbalance (pages : List Page) (addr : Nat × Nat) (idx : Nat) (vid : String) (delta : Int) :=
  (blockAt pages addr idx).map (fun p => (p.1, excess p.2)) = some (vid, delta)

theorem of_excess {ps addr idx vid text n} (h : blockAt ps addr idx = some (vid, text))
    (hd : excess text = n) : Imbalance ps addr idx vid n := by simp [Imbalance, h, hd]

end California.Code
