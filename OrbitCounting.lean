import Geometry

namespace Polymer

abbrev Word := List (Fin 8)

def directions : List (Fin 8) := [0,1,2,3,4,5,6,7]

def allWords : Nat → List Word
  | 0 => [[]]
  | n+1 => directions.flatMap (fun d => (allWords n).map (d :: ·))

def diagonalCount (w : Word) : Nat := w.countP (fun d => d.val % 2 == 1)

def walks (a b : Nat) : List Word :=
  (allWords (a+b)).filter (fun w => decide (vertices w).Nodup && (diagonalCount w == b))

def sameShape (w v : Word) : Bool := directions.any (fun g => actWord g w == v)

def representative (ws : List Word) (w : Word) : Option Word := ws.find? (sameShape w)

def isRepresentative (ws : List Word) (w : Word) : Bool := representative ws w == some w

def rootedCount (a b : Nat) : Nat := (walks a b).length

def shapeCount (a b : Nat) : Nat := (walks a b).countP (isRepresentative (walks a b))

def correction (a b : Nat) : Nat :=
  if a+b = 0 then 7 else if a=0 ∨ b=0 then 4 else 0

-- Orbit lemmas

private def product (g h : Fin 8) : Fin 8 :=
  ⟨((g.val % 4 + (if g.val < 4 then h.val%4 else 4-h.val%4)) % 4 +
    (if (g.val < 4) ↔ (h.val < 4) then 0 else 4)) % 8, by omega⟩

private def inverse (g : Fin 8) : Fin 8 :=
  ⟨if g.val < 4 then (4-g.val)%4 else g.val, by split <;> omega⟩

private theorem dir_product : ∀ g h d, actDir (product g h) d = actDir g (actDir h d) := by decide
private theorem dir_zero : ∀ d, actDir 0 d = d := by decide
private theorem prod_inverse : ∀ g, product (inverse g) g = 0 := by decide
private theorem prod_inverse' : ∀ g, product g (inverse g) = 0 := by decide
private theorem all_directions : ∀ g : Fin 8, g ∈ directions := by decide
private theorem dirs_nodup : directions.Nodup := by decide
private theorem left_permute : ∀ g, (directions.map (product g)).Perm directions := by decide

private theorem word_product (g h : Fin 8) (w : Word) :
    actWord (product g h) w = actWord g (actWord h w) := by
  induction w with
  | nil => rfl
  | cons d w ih => simpa only [actWord, List.map_cons, dir_product] using congrArg (actDir g (actDir h d) :: ·) ih

private theorem word_zero (w : Word) : actWord 0 w = w := by
  rw [actWord, show actDir 0 = id from funext dir_zero, List.map_id]

private theorem inject_word (g : Fin 8) (x y : Word) (h : actWord g x = actWord g y) : x=y := by
  simpa only [← word_product, prod_inverse, word_zero] using congrArg (actWord (inverse g)) h

private theorem same_iff (w v : Word) : sameShape w v ↔ ∃ g, actWord g w = v := by
  simp [sameShape, List.any_eq_true, all_directions]

private theorem same_action (w v : Word) (g : Fin 8) : sameShape (actWord g w) v = sameShape w v := by
  apply Bool.eq_iff_iff.mpr
  rw [same_iff, same_iff]
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨product h g, word_product ..⟩
  · rintro ⟨h,rfl⟩
    refine ⟨product h (inverse g), ?_⟩
    rw [word_product, ← word_product (inverse g) g, prod_inverse, word_zero]

private theorem rep_action (ws : List Word) (w : Word) (g : Fin 8) :
    representative ws (actWord g w) = representative ws w := by
  unfold representative
  rw [show sameShape (actWord g w) = sameShape w from funext (fun v => same_action w v g)]

private theorem rep_exists (ws : List Word) (w : Word) (hw : w ∈ ws) :
    ∃ g, representative ws w = some (actWord g w) := by
  cases he : representative ws w with
  | none =>
    have hh := (List.find?_eq_none.mp he) w hw
    exact False.elim (hh ((same_iff ..).2 ⟨0, word_zero w⟩))
  | some v =>
    obtain ⟨g,rfl⟩ := (same_iff w v).1 (List.find?_some he)
    exact ⟨g,rfl⟩

theorem mem_walks (w : Word) (a b : Nat) :
    w ∈ walks a b ↔ w.length = a+b ∧ selfAvoid w ∧ diagonalCount w=b := by
  have enum (n : Nat) (x : Word) : x ∈ allWords n ↔ x.length = n := by
    induction n generalizing x with
    | zero => simp [allWords]
    | succ n ih =>
      cases x with
      | nil => simp [allWords]
      | cons d x => simp [allWords, List.mem_flatMap, all_directions, ih]
  simp [walks, enum, selfAvoid]

private theorem nodup_map_inj (xs : List α) (f : α → β) (hi : ∀ x y, f x = f y → x=y)
    (hn : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases List.nodup_cons.mp hn with ⟨hx,ht⟩
    apply List.nodup_cons.mpr
    constructor
    · rintro hl
      obtain ⟨y,hy,he⟩ := List.mem_map.mp hl
      exact hx (hi y x he ▸ hy)
    · exact ih ht

theorem walks_nodup (a b : Nat) : (walks a b).Nodup := by
  have enum (n : Nat) : (allWords n).Nodup := by
    induction n with
    | zero => simp [allWords]
    | succ n ih =>
      apply List.pairwise_flatMap.mpr
      constructor
      · intro d hd
        exact nodup_map_inj _ _ (fun _ _ h => (List.cons.inj h).2) ih
      · apply List.Pairwise.imp _ dirs_nodup
        intro x y h v hv w hw
        obtain ⟨v',_,rfl⟩ := List.mem_map.mp hv
        obtain ⟨w',_,rfl⟩ := List.mem_map.mp hw
        exact fun he => h (List.cons.inj he).1
  exact (enum _).filter _

private theorem diagonal_action (g : Fin 8) (w : Word) : diagonalCount (actWord g w) = diagonalCount w := by
  simp [diagonalCount, actWord, Function.comp_def, actDir_parity]

private theorem walk_action (g : Fin 8) (w : Word) (a b : Nat) :
    actWord g w ∈ walks a b ↔ w ∈ walks a b := by
  simp only [mem_walks, selfAvoid_actWord, diagonal_action]
  simp [actWord]

private theorem perm_walks (g : Fin 8) (a b : Nat) :
    ((walks a b).map (actWord g)).Perm (walks a b) := by
  apply (List.perm_ext_iff_of_nodup (nodup_map_inj _ _ (inject_word g) (walks_nodup ..)) (walks_nodup ..)).2
  intro w
  rw [List.mem_map]
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact (walk_action ..).2 hu
  · intro hw
    refine ⟨actWord (inverse g) w,(walk_action ..).2 hw,?_⟩
    rw [← word_product, prod_inverse', word_zero]

private theorem representative_multiplicity (ws : List Word) (w : Word) (hw : w ∈ ws) :
    directions.countP (fun g => isRepresentative ws (actWord g w)) =
    directions.countP (fun g => actWord g w == w) := by
  obtain ⟨h,hh⟩ := rep_exists ws w hw
  rw [← (left_permute h).countP_eq (fun g => isRepresentative ws (actWord g w)), List.countP_map]
  apply List.countP_congr
  intro g _
  simp only [Function.comp_apply, isRepresentative, rep_action, hh, beq_iff_eq, Option.some.injEq, word_product]
  exact ⟨fun e => (inject_word h _ _ e).symm, fun e => congrArg (actWord h) e.symm⟩

/-- Each anchored legal walk shares its square-symmetry orbit with exactly one
    word counted by the representative predicate. -/
theorem unique_representative (a b : Nat) (w : Word) (hw : w ∈ walks a b) :
    ∃ v, v ∈ walks a b ∧ sameShape w v ∧ isRepresentative (walks a b) v ∧
      ∀ u, sameShape w u → isRepresentative (walks a b) u → u = v := by
  obtain ⟨g,hg⟩ := rep_exists (walks a b) w hw
  refine ⟨actWord g w,(walk_action ..).2 hw,(same_iff ..).2 ⟨g,rfl⟩,?_,?_⟩
  · simp only [isRepresentative, rep_action, hg, beq_self_eq_true]
  · intro u hu hr
    obtain ⟨h,rfl⟩ := (same_iff ..).1 hu
    simp only [isRepresentative, rep_action, hg, beq_iff_eq, Option.some.injEq] at hr
    exact hr.symm

private theorem swap_counts (xs : List α) (ys : List β) (p : α → β → Bool) :
    (xs.map (fun x => ys.countP (p x))).sum =
    (ys.map (fun y => xs.countP (fun x => p x y))).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.countP_nil]
    induction ys with
    | nil => rfl
    | cons _ ys ih => simpa only [List.map_cons, List.sum_cons, Nat.zero_add] using ih
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction ys with
    | nil => simp
    | cons y ys hy =>
      simp only [List.map_cons, List.sum_cons, List.countP_cons] at hy ⊢
      split <;> omega

private theorem burnside (a b : Nat) :
    8 * shapeCount a b =
    ((walks a b).map (fun w => directions.countP (fun g => actWord g w == w))).sum := by
  let ws := walks a b
  let r := isRepresentative ws
  have hon (g : Fin 8) : ws.countP (fun w => r (actWord g w)) = ws.countP r := by
    simpa only [List.countP_map, Function.comp_def] using (perm_walks g a b).countP_eq r
  calc
    8 * shapeCount a b = (directions.map (fun g => ws.countP (fun w => r (actWord g w)))).sum := by
      simp only [hon, directions, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      change 8 * ws.countP r = _
      omega
    _ = (ws.map (fun w => directions.countP (fun g => r (actWord g w)))).sum := swap_counts .. 
    _ = _ := congrArg List.sum (List.map_congr_left fun w hw => representative_multiplicity ws w hw)

private def straight (w : Word) : Bool :=
  directions.any (fun d => List.replicate w.length d == w)

private theorem straight_iff (w : Word) : straight w ↔ ∃ d, w = List.replicate w.length d := by
  simp only [straight, List.any_eq_true, all_directions, true_and, beq_iff_eq]
  exact exists_congr fun _ => eq_comm

private theorem rep_dir_inj (n : Nat) (hn : n ≠ 0) (x y : Fin 8) :
    List.replicate n x = List.replicate n y → x=y := by
  cases n with
  | zero => contradiction
  | succ n => exact fun h => (List.cons.inj h).1

private theorem rep_stab (n : Nat) (hn : n ≠ 0) (d : Fin 8) :
    directions.countP (fun g => actWord g (List.replicate n d) == List.replicate n d) = 2 := by
  have table : ∀ d : Fin 8, directions.countP (fun g => actDir g d == d) = 2 := by decide
  rw [← table d]
  apply List.countP_congr
  intro g _
  simp only [actWord, List.map_replicate, beq_iff_eq]
  exact ⟨rep_dir_inj n hn _ _, congrArg (List.replicate n)⟩

private theorem stab_size (w : Word) (hn : w ≠ []) (ha : selfAvoid w) :
    directions.countP (fun g => actWord g w == w) = 1 + (if straight w then 1 else 0) := by
  by_cases ht : straight w
  · obtain ⟨d,he⟩ := (straight_iff w).1 ht
    simp only [ht, if_true, Nat.reduceAdd]
    have hlen : w.length ≠ 0 := by simpa using hn
    simpa only [← he] using rep_stab w.length hlen d
  · rw [if_neg ht, Nat.add_zero]
    have table : directions.countP (fun g => g == 0) = 1 := by decide
    rw [← table]
    apply List.countP_congr
    intro g _
    simp only [beq_iff_eq]
    constructor
    · intro he
      by_cases hg : g=0
      · exact hg
      · obtain ⟨d,_,hh⟩ := (fixed_word_iff g w hg hn ha).1 he
        exact False.elim (ht ((straight_iff w).2 ⟨d,hh⟩))
    · rintro rfl
      exact word_zero w

private theorem sum_stab (a b : Nat) (hn : a+b ≠ 0) :
    8*shapeCount a b = rootedCount a b + (walks a b).countP straight := by
  rw [burnside]
  have changeWeight : (walks a b).map (fun w => directions.countP (fun g => actWord g w == w)) =
      (walks a b).map (fun w => 1 + (if straight w then 1 else 0)) := by
    apply List.map_congr_left
    intro w hw
    rcases (mem_walks ..).1 hw with ⟨hl,ha,_⟩
    apply stab_size w _ ha
    rintro rfl
    exact hn hl.symm
  rw [changeWeight]
  unfold rootedCount
  generalize walks a b = ws
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.countP_cons] at *
    split <;> omega

private theorem count_straight (a b : Nat) (hn : a+b ≠ 0) :
    (walks a b).countP straight = if a=0 ∨ b=0 then 4 else 0 := by
  let n := a+b
  let ds := directions.filter (fun d => diagonalCount (List.replicate n d) == b)
  have hp : ((walks a b).filter straight).Perm (ds.map (List.replicate n)) := by
    apply (List.perm_ext_iff_of_nodup ((walks_nodup a b).filter _)
      (nodup_map_inj _ _ (rep_dir_inj n hn) (dirs_nodup.filter _))).2
    intro w
    simp only [List.mem_filter, mem_walks, straight_iff, List.mem_map]
    constructor
    · rintro ⟨⟨hl,_,hc⟩,d,hd⟩
      rw [hl] at hd
      refine ⟨d,⟨all_directions d,?_⟩,hd.symm⟩
      change (diagonalCount (List.replicate (a+b) d) == b) = true
      simpa only [← hd, beq_iff_eq] using hc
    · rintro ⟨d,hm,rfl⟩
      obtain ⟨_,hc⟩ := hm
      exact ⟨⟨List.length_replicate, selfAvoid_replicate .., beq_iff_eq.mp hc⟩,d,by simp⟩
  rw [List.countP_eq_length_filter, hp.length_eq, List.length_map]
  unfold ds n
  have table : ∀ (x y : Bool),
      (directions.filter (fun d => if d.val % 2 == 1 then x else y)).length =
      (if x then 4 else 0) + (if y then 4 else 0) := by decide
  have counts (d : Fin 8) : (diagonalCount (List.replicate (a+b) d) == b) =
      (if d.val % 2 == 1 then a+b == b else 0 == b) := by
    unfold diagonalCount
    rw [List.countP_replicate]
    split <;> rfl
  rw [show (fun d => diagonalCount (List.replicate (a+b) d) == b) = _ from funext counts, table]
  simp only [beq_iff_eq]
  split <;> split <;> split <;> omega

/-- Exact number of square-symmetry classes of anchored vertex-self-avoiding walks,
    with prescribed counts of axial and diagonal edges. -/
theorem orbit_formula (a b : Nat) :
    8 * shapeCount a b = rootedCount a b + correction a b := by
  by_cases hn : a+b = 0
  · obtain ⟨rfl,rfl⟩ : a=0 ∧ b=0 := by omega
    decide
  · rw [sum_stab a b hn, count_straight a b hn]
    simp only [correction, if_neg hn]

theorem shapeCount_eq (a b : Nat) :
    shapeCount a b = (rootedCount a b + correction a b) / 8 := by
  have h := orbit_formula a b
  omega

end Polymer
