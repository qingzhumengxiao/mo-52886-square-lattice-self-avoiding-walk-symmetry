import Std

namespace Polymer

abbrev Point := Int × Int

/-- East, northeast, north, northwest, west, southwest, south, southeast. -/
def point (d : Fin 8) : Point :=
  match d.val with
  | 0 => (1,0)
  | 1 => (1,1)
  | 2 => (0,1)
  | 3 => (-1,1)
  | 4 => (-1,0)
  | 5 => (-1,-1)
  | 6 => (0,-1)
  | _ => (1,-1)

def plus (a b : Point) : Point := (a.1+b.1,a.2+b.2)

/-- The initial vertex followed by the successive integer-lattice positions. -/
def vertices : List (Fin 8) → List Point
  | [] => [(0,0)]
  | d :: rest => (0,0) :: (vertices rest).map (plus (point d))

def selfAvoid (w : List (Fin 8)) : Prop := (vertices w).Nodup

def actDir (g d : Fin 8) : Fin 8 :=
  ⟨(if g.val < 4 then 2*g.val+d.val else 2*(g.val-4)+8-d.val) % 8, by omega⟩

def actWord (g : Fin 8) (w : List (Fin 8)) : List (Fin 8) := w.map (actDir g)

def actPoint (g : Fin 8) (p : Point) : Point :=
  match g.val with
  | 0 => p
  | 1 => (-p.2,p.1)
  | 2 => (-p.1,-p.2)
  | 3 => (p.2,-p.1)
  | 4 => (p.1,-p.2)
  | 5 => (p.2,p.1)
  | 6 => (-p.1,p.2)
  | _ => (-p.2,-p.1)

-- Geometry lemmas

private def dot (p q : Point) : Int := p.1*q.1+p.2*q.2

theorem actDir_parity : ∀ g d : Fin 8, (actDir g d).val % 2 = d.val % 2 := by decide

theorem nonidentity_rotation_fixes_no_dir :
    ∀ g d : Fin 8, g ≠ 0 → g.val < 4 → actDir g d ≠ d := by decide

theorem reflection_fixed_dirs :
    ∀ g d : Fin 8, 4 ≤ g.val → (actDir g d = d ↔ d.val = g.val-4 ∨ d.val = g.val) := by
  decide

theorem fixed_directions_parallel : ∀ (g d e : Fin 8), g ≠ 0 →
    actDir g d = d → actDir g e = e → d = e ∨ plus (point d) (point e) = (0,0) := by decide

private theorem point_action : ∀ g d, point (actDir g d) = actPoint g (point d) := by decide

private theorem action_origin (g : Fin 8) : actPoint g (0,0) = (0,0) := by
  unfold actPoint
  split <;> decide

private theorem action_add (g : Fin 8) (p q : Point) :
    actPoint g (plus p q) = plus (actPoint g p) (actPoint g q) := by
  unfold actPoint
  split <;> simp [plus, Int.neg_add]

private theorem action_injective (g : Fin 8) (p q : Point) :
    actPoint g p = actPoint g q → p = q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨z,t⟩
  unfold actPoint
  split <;> simp <;> grind

private theorem plus_injective (p q r : Point) : plus p q = plus p r → q = r := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨a,b⟩
  rcases r with ⟨c,d⟩
  simp [plus]

private theorem nodup_map_iff (f : α → β) (hf : ∀ p q, f p = f q → p = q) (s : List α) :
    (s.map f).Nodup ↔ s.Nodup := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, ih]
    constructor
    · rintro ⟨hn,hs⟩
      exact ⟨fun ha => hn ⟨a,ha,rfl⟩, hs⟩
    · rintro ⟨hn,hs⟩
      exact ⟨fun ⟨x,hx,heq⟩ => hn (hf x a heq ▸ hx), hs⟩

theorem vertices_actWord (g : Fin 8) (w : List (Fin 8)) :
    vertices (actWord g w) = (vertices w).map (actPoint g) := by
  induction w with
  | nil => simp [actWord,vertices,action_origin]
  | cons d w ih =>
    change (0,0) :: (vertices (actWord g w)).map (plus (point (actDir g d))) =
      ((0,0) :: (vertices w).map (plus (point d))).map (actPoint g)
    rw [ih, List.map_cons, action_origin, List.map_map, List.map_map, point_action]
    congr 1
    apply List.map_congr_left
    intro p hp
    exact (action_add g (point d) p).symm

theorem selfAvoid_actWord (g : Fin 8) (w : List (Fin 8)) :
    selfAvoid (actWord g w) ↔ selfAvoid w := by
  unfold selfAvoid
  rw [vertices_actWord]
  exact nodup_map_iff _ (action_injective g) _

theorem selfAvoid_tail (d : Fin 8) (w : List (Fin 8)) :
    selfAvoid (d :: w) → selfAvoid w := by
  intro h
  exact (nodup_map_iff _ (plus_injective (point d)) _).mp (List.nodup_cons.mp h).2

private theorem origin_mem (w : List (Fin 8)) : ((0,0) : Point) ∈ vertices w := by
  cases w <;> simp [vertices]

private theorem no_immediate_return (d e : Fin 8) (w : List (Fin 8))
    (h : selfAvoid (d :: e :: w)) : plus (point d) (point e) ≠ (0,0) := by
  intro he
  apply (List.nodup_cons.mp h).1
  apply List.mem_map.mpr
  refine ⟨point e, ?_, he⟩
  change point e ∈ (0,0) :: (vertices w).map (plus (point e))
  apply List.mem_cons_of_mem
  exact List.mem_map.mpr ⟨(0,0),origin_mem w,by simp [plus]⟩

private theorem fixed_cons {g : Fin 8} (hg : g ≠ 0) (rest : List (Fin 8)) (d : Fin 8)
    (h : selfAvoid (d :: rest)) (hf : actWord g (d :: rest) = d :: rest) :
    d :: rest = List.replicate (rest.length+1) d := by
  induction rest generalizing d with
  | nil => rfl
  | cons e w ih =>
    have hfix : actDir g d = d ∧ actWord g (e :: w) = e :: w := List.cons.inj hf
    have efix : actDir g e = e := (List.cons.inj hfix.2).1
    have de : d = e := (fixed_directions_parallel g d e hg hfix.1 efix).resolve_right
      (no_immediate_return d e w h)
    subst e
    have tail := ih d (selfAvoid_tail _ _ h) hfix.2
    change d :: d :: w = d :: List.replicate (w.length+1) d
    exact congrArg (List.cons d) tail

theorem fixed_word_iff (g : Fin 8) (w : List (Fin 8)) (hg : g ≠ 0) (hw : w ≠ [])
    (h : selfAvoid w) :
    actWord g w = w ↔ ∃ d, actDir g d = d ∧ w = List.replicate w.length d := by
  cases w with
  | nil => contradiction
  | cons d w =>
    constructor
    · intro hf
      exact ⟨d,(List.cons.inj hf).1,fixed_cons hg w d h hf⟩
    · rintro ⟨e,he,hw'⟩
      rw [hw']
      simp [actWord,he]

private theorem unit_dot_pos : ∀ d : Fin 8, 0 < dot (point d) (point d) := by decide

private theorem dot_plus (p q r : Point) : dot p (plus q r) = dot p q + dot p r := by
  simp [dot,plus,Int.mul_add]
  omega

private theorem repeat_forward (d : Fin 8) (n : Nat) :
    ∀ p ∈ vertices (List.replicate n d), 0 ≤ dot (point d) p := by
  induction n with
  | zero => simp [vertices,dot]
  | succ n ih =>
    intro p hp
    rw [List.replicate_succ] at hp
    rcases List.mem_cons.mp hp with h | h
    · subst p; simp [dot]
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      rw [dot_plus]
      have := ih q hq
      have := unit_dot_pos d
      omega

theorem selfAvoid_replicate (n : Nat) (d : Fin 8) : selfAvoid (List.replicate n d) := by
  induction n with
  | zero => simp [selfAvoid,vertices]
  | succ n ih =>
    rw [List.replicate_succ]
    apply List.nodup_cons.mpr
    constructor
    · intro hz
      obtain ⟨p,hp,heq⟩ := List.mem_map.mp hz
      have hd := dot_plus (point d) (point d) p
      rw [heq] at hd
      have h0 : dot (point d) (0,0) = 0 := by simp [dot]
      have := unit_dot_pos d
      have := repeat_forward d n p hp
      omega
    · exact (nodup_map_iff _ (plus_injective (point d)) _).mpr ih

end Polymer
