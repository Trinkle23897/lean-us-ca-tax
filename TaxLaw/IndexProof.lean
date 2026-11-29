import TaxLaw.Whole
namespace TaxLaw.Whole
open Evidence
-- Positions and sizes are *untrusted* search hints. A misplaced leaf
-- can cause failure, but never proves that an unrelated draft exists.
inductive Registry where
  | one (d : Draft)
  | fork (leftSize : Nat) (left right : Registry)
def Registry.rows : Registry → List Draft
  | .one d => [d]
  | .fork _ l r => l.rows ++ r.rows
def Registry.presents (i : Nat) (k : Anchor) (year : Nat) : Registry → Bool
  | .one d => decide (d.sectionVersion = k ∧ d.year = year)
  | .fork n l r => if i < n then l.presents i k year else r.presents (i-n) k year
def Registry.checkHints (r : Registry) (year : Nat) : List Anchor → List Nat → Bool
  | [],[] => true
  | k::ks, i::is => r.presents i k year && r.checkHints year ks is
  | _,_ => false

theorem hint_sound (r : Registry) (i : Nat) (k : Anchor) (year : Nat)
    (hit : r.presents i k year) : hasModel r.rows k year := by
  induction r generalizing i with
  | one d => simpa [hasModel,Registry.rows,Registry.presents] using hit
  | fork n l t left right =>
    simp only [Registry.presents] at hit
    simp only [Registry.rows,hasModel,List.any_append,Bool.or_eq_true]
    split at hit
    · exact .inl (left i hit)
    · exact .inr (right (i-n) hit)

private theorem hints_match (r : Registry) (y : Nat) (ks : List Anchor) (is : List Nat)
    (ok : r.checkHints y ks is) : ks.all (fun k => hasModel r.rows k y) := by
  induction ks generalizing is with
  | nil => rfl
  | cons k ks ih =>
    cases is with
    | nil => simp [Registry.checkHints] at ok
    | cons i is =>
      simp only [Registry.checkHints,Bool.and_eq_true] at ok
      simp only [List.all_cons,Bool.and_eq_true]
      exact ⟨hint_sound _ _ _ _ ok.1,ih _ ok.2⟩
theorem check_group (r : Registry) (y : Nat) (ks : List Anchor) (is : List Nat)
    (ok : (!ks.isEmpty && r.checkHints y ks is) = true) : allModelled ks r.rows y = true := by
  rw [Bool.and_eq_true] at ok
  simp only [allModelled,Bool.and_eq_true]
  exact ⟨ok.1,hints_match r y ks is ok.2⟩

theorem uncovered (ks : List Anchor) (ds : List Draft) (y : Nat) (k : Anchor)
    (needed : ks.contains k) (absent : hasModel ds k y = false) :
    allModelled ks ds y = false := by
  cases h : allModelled ks ds y with
  | false => rfl
  | true =>
    simp only [allModelled,Bool.and_eq_true,List.all_eq_true] at h
    have := h.2 k (by simpa using needed)
    simp [absent] at this

/-- Reuse the proved parts. A repeated or missed locator is checked separately
    against the edition inventory when the resulting list is extracted. -/
theorem collect_groups (ds : List Draft) (y : Nat)
    (xs : List {ks : List Anchor // allModelled ks ds y = true}) (nonempty : xs ≠ []) :
    allModelled (xs.map Subtype.val).flatten ds y = true := by
  have good (p : {ks : List Anchor // allModelled ks ds y = true}) :
      p.val ≠ [] ∧ ∀ k ∈ p.val, hasModel ds k y = true := by
    simpa [allModelled] using p.property
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil xs nonempty
  obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil p.val (good p).1
  have incl : k ∈ (xs.map Subtype.val).flatten := by
    exact List.mem_flatten.mpr ⟨p.val,List.mem_map.mpr ⟨p,hp,rfl⟩,hk⟩
  have ne : (xs.map Subtype.val).flatten ≠ [] := by
    intro z; rw [z] at incl; contradiction
  have goal (l : List Anchor) (nn : l ≠ [])
      (each : ∀ k ∈ l, hasModel ds k y = true) : allModelled l ds y = true := by
    simpa [allModelled] using And.intro nn each
  apply goal _ ne
  intro anchor member
  obtain ⟨_,ref,pos⟩ := List.mem_flatten.mp member
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp ref
  exact (good q).2 anchor pos

end TaxLaw.Whole
