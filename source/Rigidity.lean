import Std

/-! Periodic extremizers for one-dimensional integer packings.
    Companion manuscript by 梁家聪, author-review version v1.
    Proof development used OpenAI Codex as disclosed in the manuscript.
    Lean 4.19.0; only the standard library is required.
    All intervals of indices below are half open unless specified otherwise. -/
namespace Nonmixed

/-- The tile has k = b-q unit gaps and m gaps of length b. -/
structure Params where
  q : Nat
  b : Int
  m : Int
  two : 2 ≤ q
  room : (q : Int) < b
  enough : (q : Int) ≤ m+1

namespace Params
def k (p : Params) : Int := p.b - p.q
def H (p : Params) : Int := (p.m+1)*p.b
def P (p : Params) : Int := (p.m+2)*p.b-p.q
theorem bpos (p : Params) : 0 < p.b := by have := p.room; omega
theorem kpos (p : Params) : 0 < p.k := by have := p.room; unfold k; omega
theorem mpos (p : Params) : 0 < p.m := by have := p.two; have := p.enough; omega
theorem b_le_H (p : Params) : p.b ≤ p.H := by
  have h := Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ p.m+1 by have := p.mpos; omega)
    (Int.le_of_lt p.bpos)
  simpa [H] using h
theorem period_eq (p : Params) : p.P = p.H+p.k := by
  unfold P H k
  rw [show p.m+2=p.m+1+1 by omega, Int.add_mul, Int.one_mul]
  omega
end Params

def Tile (p : Params) (z : Int) : Prop :=
  (0 ≤ z ∧ z ≤ p.k) ∨ ∃ j : Int, 1 ≤ j ∧ j ≤ p.m ∧ z = p.k+j*p.b

def Forbidden (p : Params) (d : Int) : Prop :=
  ∃ j r : Int, 0 ≤ j ∧ j ≤ p.m ∧ 0 ≤ r ∧ r ≤ p.k ∧ d = j*p.b+r

theorem tile_difference {p : Params} {d : Int} (hd : 0 < d) :
    (∃ u v, Tile p u ∧ Tile p v ∧ u-v=d) ↔ Forbidden p d := by
  have hm := p.mpos
  have hk := p.kpos
  constructor
  · rintro ⟨u,v,hu,hv,he⟩
    rcases hu with hu | ⟨i,hi,him,hiu⟩ <;> rcases hv with hv | ⟨j,hj,hjm,hjv⟩
    · exact ⟨0,d,by omega,by omega,by omega,by omega,by simp⟩
    · have h := Int.mul_nonneg (show 0 ≤ j by omega) (Int.le_of_lt p.bpos)
      omega
    · exact ⟨i,p.k-v,by omega,him,by omega,by omega,by omega⟩
    · have hlt : j < i := Int.lt_of_mul_lt_mul_right (show j*p.b < i*p.b by omega)
        (Int.le_of_lt p.bpos)
      exact ⟨i-j,0,by omega,by omega,by omega,by omega,by rw [Int.sub_mul]; omega⟩
  · rintro ⟨j,r,hj,hjm,hr,hrk,he⟩
    by_cases hz : j=0
    · subst j
      exact ⟨r,0,Or.inl ⟨hr,hrk⟩,Or.inl ⟨by omega,by omega⟩,by simpa using he.symm⟩
    · exact ⟨p.k+j*p.b,p.k-r,Or.inr ⟨j,by omega,hjm,rfl⟩,
        Or.inl ⟨by omega,by omega⟩,by omega⟩

/-- Short positive distances are legal precisely at the last q-1 residues. -/
def Safe (p : Params) (d : Int) : Prop :=
  0 < d ∧ (p.H ≤ d ∨ p.k < d % p.b)

theorem safe_iff {p : Params} {d : Int} :
    Safe p d ↔ 0 < d ∧ ¬ Forbidden p d := by
  have hb := p.bpos
  have hk : p.k < p.b := by unfold Params.k; have := p.two; omega
  constructor
  · rintro ⟨hd,hs⟩
    refine ⟨hd,?_⟩
    rintro ⟨j,r,hj,hjm,hr,hrk,he⟩
    have hmul := Int.mul_le_mul_of_nonneg_right hjm (Int.le_of_lt hb)
    have hH : p.H=p.m*p.b+p.b := by simp [Params.H,Int.add_mul]
    have hmod : d % p.b = r := by
      rw [he,Int.add_comm,Int.add_mul_emod_self,Int.emod_eq_of_lt hr (by omega)]
    rcases hs with hs | hs <;> omega
  · rintro ⟨hd,hf⟩
    refine ⟨hd,?_⟩
    by_cases hH : p.H ≤ d
    · exact Or.inl hH
    · apply Or.inr
      apply Classical.byContradiction
      intro hsmall
      have hquot := Int.ediv_lt_of_lt_mul hb (show d < (p.m+1)*p.b by exact Int.lt_of_not_ge hH)
      exact hf ⟨d/p.b,d%p.b,Int.ediv_nonneg (by omega) (by omega),by omega,
        Int.emod_nonneg _ (by omega),by omega,by have := Int.emod_add_ediv' d p.b; omega⟩

def Legal (p : Params) (x : Nat → Int) : Prop :=
  ∀ i j, i < j → Safe p (x j-x i)

def Packing (p : Params) (x : Nat → Int) : Prop :=
  ∀ i j, i < j → x i < x j ∧ ∀ u v, Tile p u → Tile p v → x i+u ≠ x j+v

theorem packing_iff {p : Params} {x : Nat → Int} : Packing p x ↔ Legal p x := by
  constructor
  · intro hp i j hij
    obtain ⟨hlt,hdis⟩ := hp i j hij
    apply safe_iff.mpr
    refine ⟨by omega,?_⟩
    intro hf
    obtain ⟨u,v,hu,hv,he⟩ := (tile_difference (by omega)).mpr hf
    exact hdis u v hu hv (by omega)
  · intro hl i j hij
    obtain ⟨hd,hf⟩ := safe_iff.mp (hl i j hij)
    refine ⟨by omega,?_⟩
    intro u v hu hv he
    exact hf ((tile_difference hd).mp ⟨u,v,hu,hv,by omega⟩)

private theorem min_gap {p : Params} {d : Int} (hs : Safe p d) : p.k < d := by
  obtain ⟨hd,h⟩ := hs
  have hb := p.b_le_H
  have hk : p.k < p.b := by unfold Params.k; have := p.two; omega
  by_cases hdb : d < p.b
  · rw [Int.emod_eq_of_lt (by omega) hdb] at h
    omega
  · omega

private theorem neg_residue {b d : Int} (hb : 0 < b) (hd : 0 < d%b) :
    (-d)%b = b-d%b := by
  rw [Int.neg_emod_eq_sub_emod, ← Int.sub_emod_emod]
  have h := Int.emod_lt_of_pos d hb
  apply Int.emod_eq_of_lt <;> omega

private theorem short_label {p : Params} {d : Int} (hs : Safe p d) (hH : d < p.H) :
    0 < (-d)%p.b ∧ (-d)%p.b < p.q := by
  obtain ⟨_,h⟩ := hs
  have hr : p.k < d%p.b := by omega
  have hk := p.kpos
  have hl := Int.emod_lt_of_pos d p.bpos
  rw [neg_residue p.bpos (by omega)]
  unfold Params.k at hr
  omega

/- A finite injection cannot omit a value. We give the elementary proof so
that the file needs no external combinatorics or arithmetic library. -/
private theorem card_bound {n m : Nat} {f : Nat → Nat}
    (bound : ∀ i, i<n → f i<m)
    (inj : ∀ i j, i<j → j<n → f i≠f j) : n≤m := by
  induction m generalizing n f with
  | zero =>
    by_cases h : n=0
    · omega
    · have := bound 0 (by omega); omega
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      let g i := if f i < f n then f i else f i-1
      have bg (i) (hi : i<n) : g i<m := by
        have := bound i (by omega)
        have := bound n (by omega)
        have := inj i n hi (by omega)
        dsimp [g]; split <;> omega
      have ig (i j) (hij : i<j) (hj : j<n) : g i ≠ g j := by
        have := inj i j hij (by omega)
        have := inj i n (by omega) (by omega)
        have := inj j n hj (by omega)
        dsimp [g]; split <;> split <;> omega
      have := ih bg ig
      omega

private theorem onto {q : Nat} {f : Nat → Nat} (bound : ∀ i, i<q → f i<q)
    (inj : ∀ i j, i<j → j<q → f i≠f j) {v : Nat} (hv : v<q) :
    ∃ j, j<q ∧ f j=v := by
  apply Classical.byContradiction
  intro hn
  have miss (i) (hi : i<q) : f i≠v := fun h => hn ⟨i,hi,h⟩
  let g i := if f i<v then f i else f i-1
  have bg (i) (hi : i<q) : g i<q-1 := by
    have := bound i hi; have := miss i hi
    dsimp [g]; split <;> omega
  have ig (i j) (hij : i<j) (hj : j<q) : g i≠g j := by
    have := inj i j hij hj; have := miss i (by omega); have := miss j hj
    dsimp [g]; split <;> split <;> omega
  have := card_bound bg ig
  omega

private theorem ordered_labels {q : Nat} {f : Nat → Nat} (bound : ∀ i, i<q → f i<q)
    (order : ∀ i j, i<j → j<q → f i≠f j ∧ f i≠f j+1) :
    ∀ i, i<q → f i=i := by
  classical
  have allv (v) (hv : v<q) := onto bound (fun i j h h' => (order i j h h').1) hv
  let pos (v : Nat) := if h : v<q then Classical.choose (allv v h) else 0
  have spec (v) (hv : v<q) : pos v<q ∧ f (pos v)=v := by
    simpa [pos,hv] using Classical.choose_spec (allv v hv)
  have next (v) (hv : v+1<q) : pos v < pos (v+1) := by
    have ha := spec v (by omega); have hb := spec (v+1) hv
    by_cases hl : pos (v+1)<pos v
    · have h := (order _ _ hl ha.1).2
      omega
    · by_cases he : pos (v+1)=pos v
      · rw [he] at hb; omega
      · omega
  have growth (v t) (h : v+t<q) : pos v+t ≤ pos (v+t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have := next (v+t) (by omega)
      have := ih (by omega)
      simpa only [Nat.add_succ] using (show pos v+(t+1) ≤ pos (v+t+1) by omega)
  intro i hi
  have hlo := growth 0 i (by omega)
  simp only [Nat.zero_add] at hlo
  have hhi := growth i (q-1-i) (by omega)
  have hend := (spec (i+(q-1-i)) (by omega)).1
  have he : pos i=i := by omega
  simpa [he] using (spec i hi).2

def span (x : Nat → Int) (i t : Nat) : Int := x (i+t)-x i

private theorem mono {p : Params} {x : Nat → Int} (hx : Legal p x) {i j : Nat}
    (hi : i ≤ j) : x i ≤ x j := by
  by_cases h : i=j
  · simp [h]
  · have := (hx i j (by omega)).1; omega

/-- A short block of q centers visits consecutive residues in descending order. -/
theorem saturated_arc {p : Params} {x : Nat → Int} (hx : Legal p x)
    (a : Nat) (hspan : span x a (p.q-1) < p.H) :
    ∀ i, i<p.q → (x a-x (a+i))%p.b=(i : Int) := by
  let lab i := (x a-x (a+i))%p.b
  have hbound (i) (hi : i<p.q) : 0≤lab i ∧ lab i<(p.q : Int) := by
    by_cases hz : i=0
    · subst i; simp [lab]; have := p.two; omega
    · have hle := mono hx (show a+i≤a+(p.q-1) by omega)
      have hl := short_label (hx a (a+i) (by omega))
        (show x (a+i)-x a<p.H by unfold span at hspan; omega)
      dsimp [lab]
      rw [show x a-x (a+i) = -(x (a+i)-x a) by omega]
      omega
  let f i := (lab i).toNat
  have hf (i) (hi : i<p.q) : (f i : Int)=lab i := by
    exact Int.toNat_of_nonneg (hbound i hi).1
  have horder (i j) (hij : i<j) (hj : j<p.q) : f i≠f j ∧ f i≠f j+1 := by
    have hleft := mono hx (show a ≤ a+i by omega)
    have hright := mono hx (show a+j≤a+(p.q-1) by omega)
    have hl := short_label (hx (a+i) (a+j) (by omega))
      (show x (a+j)-x (a+i)<p.H by unfold span at hspan; omega)
    have he : (lab j-lab i)%p.b = (-(x (a+j)-x (a+i)))%p.b := by
      dsimp [lab]
      simp only [Int.emod_sub_emod,Int.sub_emod_emod]
      congr 1; omega
    rw [← he] at hl
    have hi' := hf i (by omega); have hj' := hf j hj
    constructor
    · intro hh
      rw [show lab j-lab i=0 by omega] at hl
      simp at hl
    · intro hh
      rw [show lab j-lab i= -1 by omega] at hl
      have hone : (1:Int)%p.b=1 := Int.emod_eq_of_lt (by decide) (by have := p.room; have := p.two; omega)
      have hm := neg_residue (d:=1) p.bpos (by omega)
      have := p.room; omega
  have hid := ordered_labels (f:=f) (q:=p.q)
    (fun i hi => by have := hbound i hi; have := hf i hi; omega) horder
  intro i hi
  have := hf i hi; have := hid i hi
  change lab i = _
  omega

private theorem rank_gap {b o u v t : Int}
    (hu : (o-u)%b=t) (hv : (o-v)%b=t+1) : b ∣ v-u+1 := by
  refine ⟨(o-u)/b-(o-v)/b,?_⟩
  rw [Int.mul_sub]
  have := Int.emod_add_ediv (o-u) b
  have := Int.emod_add_ediv (o-v) b
  omega

private theorem arc_gaps {p : Params} {x : Nat → Int} (hx : Legal p x)
    {a t : Nat} (hs : span x a (p.q-1)<p.H) (ht : t+1<p.q) :
    p.b ∣ x (a+t+1)-x (a+t)+1 := by
  apply rank_gap (o:=x a) (t:=(t : Int)) (saturated_arc hx a hs t (by omega))
  simpa [Nat.add_assoc] using saturated_arc hx a hs (t+1) ht

private theorem tight_gaps {p : Params} {x : Nat → Int} (hx : Legal p x)
    {a : Nat} (hs : span x a p.q ≤ p.P) :
    ∀ t, t<p.q → p.b ∣ x (a+t+1)-x (a+t)+1 := by
  have hq := p.two
  have hfirst := min_gap (hx a (a+1) (by omega))
  have hlast := min_gap (hx (a+(p.q-1)) (a+p.q) (by omega))
  rw [p.period_eq] at hs
  unfold span at hs
  intro t ht
  by_cases h : t+1<p.q
  · exact arc_gaps hx (a:=a) (by unfold span; omega) h
  · have he : a+1+(p.q-1)=a+p.q := by omega
    have hsuf : span x (a+1) (p.q-1)<p.H := by unfold span; rw [he]; omega
    have hdiv := arc_gaps hx (a:=a+1) (t:=t-1) hsuf (by omega)
    rwa [show a+1+(t-1)=a+t by omega] at hdiv

private theorem span_dvd {b : Int} {x : Nat → Int} {a t : Nat}
    (h : ∀ i, i<t → b ∣ x (a+i+1)-x (a+i)+1) : b ∣ span x a t+t := by
  induction t with
  | zero => simp [span]
  | succ t ih =>
    obtain ⟨s,hs⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨z,hz⟩ := h t (by omega)
    refine ⟨s+z,?_⟩
    rw [Int.mul_add]
    unfold span at *
    simp only [Nat.add_succ,Nat.add_zero,Int.natCast_succ] at *
    omega

private theorem residue_neg {b z t : Int} (ht : 0<t) (hb : t<b) :
    (b*z-t)%b=b-t := by
  rw [show b*z-t=(b-t)+(z-1)*b by rw [Int.sub_mul,Int.one_mul,Int.mul_comm z b]; omega,
    Int.add_mul_emod_self,Int.emod_eq_of_lt (by omega) (by omega)]

/-- The sharp local inequality, with the modular equality condition. -/
theorem window_law {p : Params} {x : Nat → Int} (hx : Legal p x) (a : Nat) :
    p.P ≤ span x a p.q ∧
    (span x a p.q = p.P → ∀ t, t<p.q → p.b ∣ x (a+t+1)-x (a+t)+1) := by
  refine ⟨?_,fun h => tight_gaps hx (show span x a p.q≤p.P by omega)⟩
  by_cases hs : span x a p.q ≤ p.P
  · obtain ⟨z,hz⟩ := span_dvd (tight_gaps hx hs)
    have hq := p.two
    have hform : span x a p.q=p.b*z-p.q := by omega
    have hr : (span x a p.q)%p.b=p.k := by
      rw [hform,residue_neg (by omega) p.room]; rfl
    have hlegal : Safe p (span x a p.q) := hx a (a+p.q) (by omega)
    have hH : p.H≤span x a p.q := by have := hlegal.2; omega
    have hu : z ≤ p.m+2 := by
      apply Int.le_of_mul_le_mul_right (a:=p.b) _ p.bpos
      rw [Int.mul_comm z p.b]
      unfold Params.P at hs; omega
    have hl : p.m+1 < z := by
      apply Int.lt_of_mul_lt_mul_right (a:=p.b) _ (Int.le_of_lt p.bpos)
      rw [Int.mul_comm z p.b]
      unfold Params.H at hH; omega
    have he : z=p.m+2 := by omega
    rw [he,Int.mul_comm] at hz
    unfold Params.P; omega
  · omega

def total (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total f n+f n

private theorem total_add (f g : Nat → Int) (n : Nat) :
    total (fun i => f i+g i) n = total f n+total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

private theorem total_shift (f : Nat → Int) (n : Nat) :
    total (fun i => f (i+1)) n = total f n+f n-f 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih]; omega

private theorem telescopes (x : Nat → Int) (a n : Nat) :
    total (fun i => x (a+i+1)-x (a+i)) n = span x a n := by
  induction n with
  | zero => simp [total,span]
  | succ n ih => simp only [total,ih,span,Nat.add_succ,Nat.add_zero]; omega

def Drift (x : Nat → Int) (n : Nat) (L : Int) : Prop := ∀ i, x (i+n)=x i+L

private theorem sum_windows {x : Nat → Int} {n : Nat} {L : Int} (hp : Drift x n L)
    (a t : Nat) : total (fun i => span x (a+i) t) n=t*L := by
  induction t with
  | zero =>
    simp [span]
    clear hp
    induction n with | zero => rfl | succ n ih => simpa [total] using ih
  | succ t ih =>
    have he : (fun i => span x (a+i) (t+1)) =
        (fun i => span x (a+i) t + (x (a+t+i+1)-x (a+t+i))) := by
      funext i; unfold span
      rw [show a+t+i=a+i+t by omega]
      change x (a+i+t+1)-x (a+i) = _
      omega
    rw [he,total_add,ih,telescopes]
    unfold span
    rw [hp]
    simp [Int.add_mul] <;> omega

def bad (p : Params) (x : Nat → Int) (i : Nat) : Int :=
  if p.P < span x i p.q then 1 else 0

private theorem bad_nonneg (p : Params) (x : Nat → Int) (i : Nat) : 0≤bad p x i := by
  unfold bad; split <;> decide

private theorem total_window_bound {p : Params} {x : Nat → Int} (hx : Legal p x)
    (a n : Nat) : n*p.P+total (fun i => bad p x (a+i)) n ≤
      total (fun i => span x (a+i) p.q) n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have h := (window_law hx (a+n)).1
    simp only [total,Int.natCast_succ,Int.add_mul,Int.one_mul]
    have hbad : p.P+bad p x (a+n)≤span x (a+n) p.q := by
      unfold bad; split <;> omega
    omega

/-- Number of strict windows in any full period is at most the integer excess. -/
theorem defect_bound {p : Params} {x : Nat → Int} {n : Nat} {L : Int}
    (hx : Packing p x) (hp : Drift x n L) (a : Nat) :
    total (fun i => bad p x (a+i)) n ≤ p.q*L-n*p.P := by
  have ht := total_window_bound (packing_iff.mp hx) a n
  rw [sum_windows hp] at ht
  omega

private theorem total_nonneg {f : Nat → Int} (h : ∀ i, 0≤f i) (n : Nat) : 0≤total f n := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih => have := h n; simp only [total]; omega

private theorem first_le_total {f : Nat → Int} (h : ∀ i, 0≤f i) {n : Nat} (hn : 0<n) :
    f 0≤total f n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have ht := total_nonneg (f:=fun i => f (i+1)) (fun i => h _) k
  rw [total_shift] at ht
  simp only [total]; omega

theorem density_bound {p : Params} {x : Nat → Int} {n : Nat} {L : Int}
    (hx : Packing p x) (hp : Drift x n L) : n*p.P ≤ p.q*L := by
  have h := defect_bound hx hp 0
  have hn := total_nonneg (f:=fun i => bad p x (0+i))
    (fun i => bad_nonneg p x _) n
  omega

private theorem exact_windows {p : Params} {x : Nat → Int} {n : Nat} {L : Int}
    (hx : Packing p x) (hn : 0<n) (hp : Drift x n L) (he : (p.q : Int)*L=n*p.P) :
    ∀ a, span x a p.q=p.P := by
  intro a
  have hu := defect_bound hx hp a
  have hl := first_le_total (f:=fun i => bad p x (a+i))
    (fun i => bad_nonneg p x _) hn
  simp only [Nat.add_zero] at hl
  have := (window_law (packing_iff.mp hx) a).1
  by_cases h : p.P < span x a p.q
  · have hb : bad p x a=1 := if_pos h
    omega
  · omega

def gap (x : Nat → Int) (i : Nat) : Int := x (i+1)-x i

def Composition (p : Params) (u : Nat → Int) : Prop :=
  (∀ i, 1≤u i) ∧ (∀ i, u (i+p.q)=u i) ∧ total u p.q=p.m+2

def Encodes (p : Params) (x : Nat → Int) (u : Nat → Int) : Prop :=
  ∀ i, gap x i=p.b*u i-1

private theorem total_const (c : Int) (n : Nat) : total (fun _ => c) n=n*c := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total,ih,Int.add_mul]

private theorem encoded_span {p : Params} {x : Nat → Int} {u : Nat → Int}
    (he : Encodes p x u) (a t : Nat) :
    span x a t=p.b*total (fun i => u (a+i)) t-t := by
  induction t with
  | zero => simp [total,span]
  | succ t ih =>
    have h := he (a+t)
    unfold span at *; unfold gap at h
    simp only [total,Int.mul_add,Int.natCast_succ]
    change x (a+t+1)-x a=_
    omega

private theorem rotate_total {q : Nat} {u : Nat → Int} (hp : ∀ i, u (i+q)=u i)
    (a : Nat) : total (fun i => u (a+i)) q = total u q := by
  induction a with
  | zero => simp
  | succ a ih =>
    have ht := total_shift (fun i => u (a+i)) q
    simp only [Nat.add_zero,hp] at ht
    rw [← ih]
    rw [show (fun i => u (a+1+i))=(fun i => u (a+(i+1))) by
      funext i; congr 1; omega]
    omega

private theorem encoded_drift {p : Params} {x : Nat → Int} {u : Nat → Int}
    (hc : Composition p u) (he : Encodes p x u) : Drift x p.q p.P := by
  intro i
  have h := encoded_span he i p.q
  rw [rotate_total hc.2.1,hc.2.2,Int.mul_comm] at h
  unfold span at h; unfold Params.P; omega

private theorem positive_spans {x : Nat → Int} (h : ∀ i, 0<gap x i) (a t : Nat) :
    (t : Int)≤span x a t := by
  induction t with
  | zero => simp [span]
  | succ t ih =>
    have hl := h (a+t)
    unfold span at *; unfold gap at hl
    change (t : Int)+1 ≤ x (a+t+1)-x a
    omega

private theorem encoded_legal {p : Params} {x : Nat → Int} {u : Nat → Int}
    (hc : Composition p u) (he : Encodes p x u) : Legal p x := by
  have hgap (i) : 0<gap x i := by
    have hm := Int.mul_le_mul_of_nonneg_left (hc.1 i) (Int.le_of_lt p.bpos)
    rw [he]; simp only [Int.mul_one] at hm
    have := p.two; have := p.room; omega
  intro i j hij
  let t := j-i
  have hj : i+t=j := by dsimp [t]; omega
  have ht : 0<t := by dsimp [t]; omega
  have hs := positive_spans hgap i t
  unfold span at hs
  rw [hj] at hs
  refine ⟨by omega,?_⟩
  by_cases hq : t<p.q
  · apply Or.inr
    have h := encoded_span he i t
    unfold span at h; rw [hj] at h
    rw [h,residue_neg (by omega) (by have := p.room; omega)]
    unfold Params.k; omega
  · apply Or.inl
    have h := positive_spans hgap (i+p.q) (t-p.q)
    have hper := encoded_drift hc he i
    unfold span at h
    rw [show i+p.q+(t-p.q)=j by omega] at h
    have := p.kpos; have := p.period_eq
    omega

private theorem coeff {p : Params} {d : Int} (hd : 0<d) (h : p.b ∣ d+1) :
    1 ≤ (d+1)/p.b ∧ d=p.b*((d+1)/p.b)-1 := by
  have he := Int.mul_ediv_cancel_of_emod_eq_zero (Int.emod_eq_zero_of_dvd h)
  have hpos := Int.lt_of_mul_lt_mul_right (a:=p.b) (b:=0) (c:=(d+1)/p.b)
    (by rw [Int.zero_mul,Int.mul_comm,he]; omega) (Int.le_of_lt p.bpos)
  omega

/-- Classification for an arbitrary period with n centers, even if it is
not primitive. The integer coefficient of each gap is unique. -/
theorem periodic_rigidity {p : Params} {x : Nat → Int} {n : Nat} {L : Int}
    (hn : 0<n) (hp : Drift x n L) :
    (Packing p x ∧ (n : Int)*p.P=p.q*L) ↔
    ∃ u, Composition p u ∧ Encodes p x u := by
  constructor
  · rintro ⟨hx,he⟩
    have allw := exact_windows hx hn hp he.symm
    have hx' := packing_iff.mp hx
    let u i := (gap x i+1)/p.b
    have hg (i) : 1≤u i ∧ gap x i=p.b*u i-1 := by
      apply coeff (hx' i (i+1) (by omega)).1
      simpa [gap] using (window_law hx' i).2 (allw i) 0 (by have := p.two; omega)
    have hen : Encodes p x u := fun i => (hg i).2
    refine ⟨u,⟨fun i => (hg i).1,?_,?_⟩,hen⟩
    · intro i
      have hi := allw i; have hj := allw (i+1)
      unfold span at *
      have hgd : gap x (i+p.q)=gap x i := by
        unfold gap
        rw [show i+p.q+1=i+1+p.q by omega]; omega
      simp [u,hgd]
    · have h := encoded_span hen 0 p.q
      simp only [Nat.zero_add] at h
      rw [allw] at h
      change p.P = p.b * total u p.q - p.q at h
      apply Int.eq_of_mul_eq_mul_right (a:=p.b) (by have := p.bpos; omega)
      rw [Int.mul_comm (total u p.q)]
      unfold Params.P at h; omega
  · rintro ⟨u,hc,he⟩
    refine ⟨packing_iff.mpr (encoded_legal hc he),?_⟩
    have htot := sum_windows hp 0 p.q
    have hw (i : Nat) : span x i p.q=p.P := by
      unfold span; rw [encoded_drift hc he]; omega
    simp only [hw,total_const] at htot
    exact htot

theorem realize_composition {p : Params} {u : Nat → Int} (hc : Composition p u) :
    ∃ x, x 0=0 ∧ Packing p x ∧ Drift x p.q p.P ∧ Encodes p x u := by
  let x i := total (fun j => p.b*u j-1) i
  have he : Encodes p x u := by intro i; simp [gap,x,total] <;> omega
  exact ⟨x,rfl,packing_iff.mpr (encoded_legal hc he),encoded_drift hc he,he⟩

def Long (p : Params) (d : Int) : Prop := p.b+p.k<d

private theorem gap_dichotomy {p : Params} {d : Int} (h : Safe p d) :
    d≤p.b-1 ∨ Long p d := by
  by_cases ha : d<p.b
  · exact Or.inl (by omega)
  · apply Or.inr
    apply Classical.byContradiction
    intro hn
    unfold Long at hn
    exact (safe_iff.mp h).2 ⟨1,d-p.b,by decide,by have := p.mpos; omega,
      by omega,by omega,by simp <;> omega⟩

private theorem sum_upper {f : Nat → Int} {n : Nat} {c : Int}
    (h : ∀ i, i<n → f i≤c) : total f n≤(n : Int)*c := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have ht := ih (fun i hi => h i (by omega))
    have := h n (by omega)
    simp only [total,Int.natCast_succ,Int.add_mul,Int.one_mul]; omega

private theorem some_long {p : Params} {x : Nat → Int} {L : Int} (hx : Legal p x)
    (hp : Drift x p.q L) (hL : p.P≤L) : ∃ a, a<p.q ∧ Long p (gap x a) := by
  apply Classical.byContradiction
  intro hn
  have hsmall (i) (hi : i<p.q) : gap x i≤p.b-1 := by
    rcases gap_dichotomy (hx i (i+1) (by omega)) with h | h
    · exact h
    · exact False.elim (hn ⟨i,hi,h⟩)
  have ht := sum_upper hsmall
  have hs := telescopes x 0 p.q
  simp only [Nat.zero_add] at hs
  change total (gap x) p.q=span x 0 p.q at hs
  have he : span x 0 p.q=L := by unfold span; rw [hp]; omega
  rw [hs,he,Int.mul_sub,Int.mul_one] at ht
  have := Int.mul_lt_mul_of_pos_right (show (p.q : Int)<p.m+2 by have := p.enough; omega) p.bpos
  unfold Params.P at hL; omega

private theorem after_long {p : Params} {x : Nat → Int} {e : Int} {a : Nat}
    (hp : Drift x p.q (p.P+e)) (he : e<p.b) (hg : Long p (gap x a)) :
    span x (a+1) (p.q-1)<p.H := by
  have hq := p.two
  unfold span
  rw [show a+1+(p.q-1)=a+p.q by omega,hp,p.period_eq]
  unfold Long gap at hg; omega

private theorem drift_gap {x : Nat → Int} {n : Nat} {L : Int} (hp : Drift x n L)
    (i : Nat) : gap x (i+n)=gap x i := by
  unfold gap
  rw [show i+n+1=i+1+n by omega,hp,hp]; omega

private theorem normal_after {p : Params} {x : Nat → Int} {e : Int}
    (hx : Legal p x) (hp : Drift x p.q (p.P+e)) (he : 0<e) (heb : e<p.b)
    (hg : Long p (gap x 0)) : ∀ i, 0<i → i<p.q → gap x i=p.b-1 := by
  have hstart : span x 1 (p.q-1)<p.H := after_long hp heb hg
  have hdiv (i) (hi : 0<i) (hiq : i<p.q) : p.b ∣ gap x i+1 := by
    have h := arc_gaps hx (a:=1) (t:=i-1) hstart (by omega)
    rwa [show 1+(i-1)=i by omega] at h
  intro i hi hiq
  rcases gap_dichotomy (hx i (i+1) (by omega)) with hs | hl
  · have hc := coeff (p:=p) (d:=gap x i) (hx i (i+1) (by omega)).1 (hdiv i hi hiq)
    have hmul := Int.mul_le_mul_of_nonneg_left hc.1 (Int.le_of_lt p.bpos)
    simp only [Int.mul_one] at hmul
    change gap x i≤p.b-1 at hs
    omega
  · have hother := arc_gaps hx (a:=i+1) (t:=p.q-(i+1)) (after_long hp heb hl) (by omega)
    rw [show i+1+(p.q-(i+1))=p.q by omega] at hother
    change p.b ∣ gap x p.q+1 at hother
    have hwrap : gap x p.q=gap x 0 := by simpa using drift_gap hp 0
    rw [hwrap] at hother
    have hwhole := span_dvd (b:=p.b) (x:=x) (a:=0) (t:=p.q) (by
      intro j hj
      simp only [Nat.zero_add]
      by_cases hz : j=0
      · subst j; exact hother
      · exact hdiv j (by omega) hj)
    have hw : span x 0 p.q = p.P+e := by unfold span; rw [hp]; omega
    rw [hw] at hwhole
    have hmod := Int.emod_eq_zero_of_dvd hwhole
    rw [show p.P+e+p.q=e+(p.m+2)*p.b by unfold Params.P; omega,
      Int.add_mul_emod_self,Int.emod_eq_of_lt (by omega) heb] at hmod
    omega

private theorem constant_span {x : Nat → Int} {a t : Nat} {c : Int}
    (h : ∀ i, i<t → gap x (a+i)=c) : span x a t=(t : Int)*c := by
  induction t with
  | zero => simp [span]
  | succ t ih =>
    have hi := ih (fun i hi => h i (by omega))
    have ht := h t (by omega)
    unfold span at *; unfold gap at ht
    change x (a+t+1)-x a=((t : Int)+1)*c
    rw [Int.add_mul,Int.one_mul]; omega

private theorem exclude_small {p : Params} {x : Nat → Int} {e : Int}
    (hq : 3≤p.q) (hx : Legal p x) (hp : Drift x p.q (p.P+e))
    (he : 0<e) (hes : e<p.b-1)
    (hg : ∀ i, 0<i → i<p.q → gap x i=p.b-1) : False := by
  let t := max 2 ((p.q : Int)-e) |>.toNat
  have ht : (t : Int)=max 2 ((p.q : Int)-e) := by
    apply Int.toNat_of_nonneg; omega
  have hlo : 2≤t := by omega
  have hhi : t<p.q := by omega
  have hs := constant_span (a:=p.q-t) (t:=t) (c:=p.b-1)
    (fun i hi => hg _ (by omega) (by omega))
  unfold span at hs
  rw [show p.q-t+t=p.q by omega] at hs
  have hper : x p.q=x 0+(p.P+e) := by simpa using hp 0
  have hbad := (safe_iff.mp (hx 0 (p.q-t) (by omega))).2
  apply hbad
  refine ⟨p.m+2-t,e-p.q+t,by have := p.enough; omega,by omega,by omega,
    by unfold Params.k; have := p.room; simp only [Int.max_def] at ht; split at ht <;> omega,?_⟩
  unfold Params.P at hper
  rw [Int.mul_sub,Int.mul_one] at hs
  rw [Int.sub_mul]; omega

/-- In the first open band above P, every q-center configuration (q ≥ 3)
has one exceptional gap. Its circumference is forced to be P+b-1. -/
theorem first_band_structure {p : Params} {x : Nat → Int} {e : Int}
    (hq : 3≤p.q) (hx : Packing p x) (hp : Drift x p.q (p.P+e))
    (he : 0<e) (heb : e<p.b) :
    e=p.b-1 ∧ ∃ a, a<p.q ∧ Long p (gap x a) ∧
      ∀ i, 0<i → i<p.q → gap x (a+i)=p.b-1 := by
  have hl := packing_iff.mp hx
  obtain ⟨a,ha,hg⟩ := some_long hl hp (by omega)
  let y i := x (a+i)
  have hy : Legal p y := fun i j h => hl (a+i) (a+j) (by omega)
  have hyp : Drift y p.q (p.P+e) := by
    intro i; simpa [y,Nat.add_assoc] using hp (a+i)
  have hyg : Long p (gap y 0) := by simpa [gap,y] using hg
  have hnorm := normal_after hy hyp he heb hyg
  refine ⟨?_,a,ha,hg,?_⟩
  · by_cases h : e<p.b-1
    · exact False.elim (exclude_small hq hy hyp he h hnorm)
    · omega
  · intro i hi hiq
    simpa [gap,y,Nat.add_assoc] using hnorm i hi hiq

/-- q-1 ordinary gaps b-1 and one closing gap, with circumference L. -/
def motif (p : Params) (L : Int) (i : Nat) : Int :=
  ((i/p.q : Nat) : Int)*L+((i%p.q : Nat) : Int)*(p.b-1)

theorem motif_drift (p : Params) (L : Int) : Drift (motif p L) p.q L := by
  intro i
  have hq : 0<p.q := by have := p.two; omega
  simp [motif,Nat.add_div_right i hq,Int.add_mul] <;> omega

private theorem width_bound (p : Params) : (p.q : Int)*(p.b-1)<p.P := by
  have := Int.mul_lt_mul_of_pos_right (show (p.q : Int)<p.m+2 by have := p.enough; omega) p.bpos
  rw [Int.mul_sub,Int.mul_one]; unfold Params.P; omega

private theorem positive_wrap {p : Params} {L t : Int} (hL : p.P≤L) (ht : t<p.q) :
    0<L-t*(p.b-1) := by
  have := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt ht)
    (show 0≤p.b-1 by have := p.bpos; omega)
  have := width_bound p
  omega

private theorem safe_res {p : Params} {d u r : Int} (hd : 0<d) (hr : 0<r)
    (hrq : r<(p.q : Int)) (he : d=p.b*u-r) : Safe p d := by
  refine ⟨hd,Or.inr ?_⟩
  rw [he,residue_neg hr (by have := p.room; omega)]
  unfold Params.k; omega

private theorem motif_legal {p : Params} {L : Int} (hL : p.P≤L)
    (wrap : ∀ t : Int, 0<t → t<(p.q : Int) → Safe p (L-t*(p.b-1))) :
    Legal p (motif p L) := by
  have hqn : 0<p.q := by have := p.two; omega
  have hb : 0<p.b-1 := by have := p.room; have := p.two; omega
  have hHL : p.H≤L := by have := p.period_eq; have := p.kpos; omega
  have hLpos : 0<L := by have := p.b_le_H; have := p.bpos; omega
  intro i j hij
  let a : Int := ((i/p.q : Nat) : Int)
  let c : Int := ((j/p.q : Nat) : Int)
  let u : Int := ((i%p.q : Nat) : Int)
  let v : Int := ((j%p.q : Nat) : Int)
  have hu : 0≤u ∧ u<(p.q : Int) := by dsimp [u]; have := Nat.mod_lt i hqn; omega
  have hv : 0≤v ∧ v<(p.q : Int) := by dsimp [v]; have := Nat.mod_lt j hqn; omega
  have hquot : i/p.q≤j/p.q := (Nat.le_div_iff_mul_le hqn).mpr
    (Nat.le_trans (Nat.div_mul_le_self i p.q) (by omega))
  have hac : a≤c := by dsimp [a,c]; omega
  have hd : motif p L j-motif p L i = (c-a)*L+(v-u)*(p.b-1) := by
    dsimp [motif,a,c,u,v]
    rw [Int.sub_mul,Int.sub_mul]; omega
  rw [hd]
  by_cases hsame : a=c
  · have hnat : i/p.q=j/p.q := by dsimp [a,c] at hsame; omega
    have hrem := Nat.mod_add_div i p.q
    rw [hnat] at hrem
    have hrem' := Nat.mod_add_div j p.q
    have huv : u<v := by dsimp [u,v]; omega
    rw [hsame,Int.sub_self,Int.zero_mul,Int.zero_add]
    apply safe_res (r:=v-u) (u:=v-u) (Int.mul_pos (by omega) hb) (by omega) (by omega)
    rw [Int.mul_sub,Int.mul_one,Int.mul_comm]
  · by_cases hone : c-a=1
    · rw [hone,Int.one_mul]
      by_cases huv : u≤v
      · have hm := Int.mul_nonneg (show 0≤v-u by omega) (Int.le_of_lt hb)
        exact ⟨by omega,Or.inl (by omega)⟩
      · have h := wrap (u-v) (by omega) (by omega)
        rwa [show L+(v-u)*(p.b-1)=L-(u-v)*(p.b-1) by rw [Int.sub_mul,Int.sub_mul]; omega]
    · have hbig := Int.mul_le_mul_of_nonneg_right (show 2≤c-a by omega) (Int.le_of_lt hLpos)
      have hpos := positive_wrap (p:=p) (t:=u-v) hL (by omega)
      have hmul : (v-u)*(p.b-1) = -((u-v)*(p.b-1)) := by rw [Int.sub_mul,Int.sub_mul]; omega
      exact ⟨by omega,Or.inl (by omega)⟩

def FitsRing (p : Params) (L : Int) : Prop :=
  ∃ x, Packing p x ∧ Drift x p.q L

theorem minimum_witness (p : Params) : FitsRing p p.P := by
  refine ⟨motif p p.P,packing_iff.mpr (motif_legal (Int.le_refl _) ?_),motif_drift p p.P⟩
  intro t ht htq
  apply safe_res (r:=(p.q : Int)-t) (u:=p.m+2-t)
    (positive_wrap (Int.le_refl _) htq) (by omega) (by omega)
  unfold Params.P
  rw [Int.mul_sub t,Int.mul_one,Int.mul_sub,Int.mul_comm p.b (p.m+2),Int.mul_comm p.b t]
  omega

theorem next_witness (p : Params) : FitsRing p (p.P+(p.b-1)) := by
  have hL : p.P≤p.P+(p.b-1) := by have := p.bpos; omega
  refine ⟨motif p _,packing_iff.mpr (motif_legal hL ?_),motif_drift p _⟩
  intro t ht htq
  have hd := positive_wrap hL htq
  by_cases he : t=1
  · refine ⟨hd,Or.inl ?_⟩
    rw [he,Int.one_mul]; have := p.period_eq; have := p.kpos; omega
  · apply safe_res (r:=(p.q : Int)-t+1) (u:=p.m+3-t) hd (by omega) (by omega)
    unfold Params.P
    rw [Int.mul_sub t,Int.mul_one,Int.mul_sub,
      show p.m+3 = (p.m+2)+1 by omega,Int.mul_add,Int.mul_one,
      Int.mul_comm p.b (p.m+2),Int.mul_comm p.b t]
    omega

/-- Complete q-center circumference spectrum below P+b. -/
theorem circumference_band {p : Params} (hq : 3≤p.q) {L : Int} (hL : L<p.P+p.b) :
    FitsRing p L ↔ L=p.P ∨ L=p.P+(p.b-1) := by
  constructor
  · rintro ⟨x,hx,hp⟩
    have hw := (window_law (packing_iff.mp hx) 0).1
    unfold span at hw
    rw [hp] at hw
    by_cases he : L=p.P
    · exact Or.inl he
    · have hp' : Drift x p.q (p.P+(L-p.P)) := by rwa [show p.P+(L-p.P)=L by omega]
      have h := (first_band_structure (e:=L-p.P) hq hx hp' (by omega) (by omega)).1
      exact Or.inr (by omega)
  · rintro (rfl | rfl)
    · exact minimum_witness p
    · exact next_witness p

/-- The boundary q=2 has no missing circumferences above the minimum. -/
theorem two_spectrum {p : Params} (hq : p.q=2) {L : Int} :
    FitsRing p L ↔ p.P≤L := by
  constructor
  · rintro ⟨x,hx,hp⟩
    have h := (window_law (packing_iff.mp hx) 0).1
    unfold span at h; rw [hp] at h; omega
  · intro hL
    by_cases he : L=p.P
    · rw [he]; exact minimum_witness p
    · refine ⟨motif p L,packing_iff.mpr (motif_legal hL ?_),motif_drift p L⟩
      intro t ht htq
      refine ⟨positive_wrap hL htq,Or.inl ?_⟩
      have ht' : t=1 := by rw [hq] at htq; omega
      rw [ht',Int.one_mul]
      have h := p.period_eq
      unfold Params.k at h
      rw [hq] at h; omega

/-- Every packing in the second circumference is a translate of the same
q-point motif. The first center after its exceptional gap is the origin here. -/
theorem second_shape {p : Params} {x : Nat → Int} (hq : 3≤p.q) (hx : Packing p x)
    (hp : Drift x p.q (p.P+(p.b-1))) :
    ∃ a, a<p.q ∧ gap x a=p.P+(p.b-1)-((p.q-1 : Nat) : Int)*(p.b-1) ∧
      ∀ t, t<p.q → x (a+1+t)=x (a+1)+(t : Int)*(p.b-1) := by
  have hb := p.room
  obtain ⟨a,ha,_,hg⟩ := (first_band_structure hq hx hp (by omega) (by omega)).2
  have h (t) (ht : t<p.q) : span x (a+1) t=(t : Int)*(p.b-1) := by
    apply constant_span
    intro i hi
    rw [show a+1+i=a+(i+1) by omega]
    exact hg (i+1) (by omega) (by omega)
  have hend := h (p.q-1) (by omega)
  unfold span at hend
  rw [show a+1+(p.q-1)=a+p.q by omega,hp] at hend
  refine ⟨a,ha,by unfold gap; omega,?_⟩
  intro t ht
  have := h t ht; unfold span at this; omega

namespace Count

/-- Pascal's definition of the binomial coefficient. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, r+1 => binom n r+binom n (r+1)

private def bump : List Nat → List Nat
  | [] => []
  | a::w => (a+1)::w

/-- Compositions of n+1 into r+1 positive parts, with the first part
equal to one in the first branch and increased by one in the second. -/
def catalogue : Nat → Nat → List (List Nat)
  | n, 0 => [[n+1]]
  | 0, _+1 => []
  | n+1, r+1 => (catalogue n r).map (1::·) ++ (catalogue n (r+1)).map bump

def Good (n r : Nat) (w : List Nat) : Prop :=
  w.length=r+1 ∧ w.sum=n+1 ∧ ∀ v∈w, 0<v

private theorem length_le_sum {w : List Nat} (h : ∀ v∈w, 0<v) : w.length≤w.sum := by
  induction w with
  | nil => decide
  | cons a w ih =>
    have ha := h a (by simp)
    have hw := ih (fun v hv => h v (by simp [hv]))
    simp only [List.length_cons,List.sum_cons]; omega

theorem catalogue_spec (n r : Nat) (w : List Nat) : w∈catalogue n r ↔ Good n r w := by
  induction n generalizing r w with
  | zero =>
    cases r with
    | zero =>
      cases w with
      | nil => simp [catalogue,Good]
      | cons a w => cases w <;> simp [catalogue,Good] <;> omega
    | succ r =>
      simp only [catalogue,List.not_mem_nil,false_iff]
      rintro ⟨hl,hs,hp⟩
      have := length_le_sum hp; omega
  | succ n ih =>
    cases r with
    | zero =>
      cases w with
      | nil => simp [catalogue,Good]
      | cons a w => cases w <;> simp [catalogue,Good] <;> omega
    | succ r =>
      simp only [catalogue,List.mem_append,List.mem_map]
      constructor
      · rintro (⟨l,hl,rfl⟩ | ⟨l,hl,rfl⟩)
        · obtain ⟨hlen,hs,hpos⟩ := (ih r l).mp hl
          simpa [Good,hlen,hs,Nat.add_comm] using hpos
        · obtain ⟨hlen,hs,hpos⟩ := (ih (r+1) l).mp hl
          cases l with
          | nil => simp at hlen
          | cons a l =>
            simp only [List.length_cons,List.sum_cons] at hlen hs
            refine ⟨by simpa [bump] using hlen,by simp [bump]; omega,?_⟩
            intro v hv; simp only [bump,List.mem_cons] at hv
            rcases hv with rfl | hv
            · omega
            · exact hpos v (by simp [hv])
      · rintro ⟨hlen,hs,hpos⟩
        cases w with
        | nil => simp at hlen
        | cons a w =>
          simp only [List.length_cons,List.sum_cons] at hlen hs
          have hpos' (v) (hv : v∈w) := hpos v (by simp [hv])
          have ha := hpos a (by simp)
          by_cases he : a=1
          · subst a
            exact Or.inl ⟨w,(ih r w).mpr ⟨by omega,by omega,hpos'⟩,rfl⟩
          · refine Or.inr ⟨(a-1)::w,(ih (r+1) _).mpr ⟨by simpa using hlen,
              by simp; omega,?_⟩,by simp [bump,show a-1+1=a by omega]⟩
            intro v hv; rcases List.mem_cons.mp hv with hh | hw
            · omega
            · exact hpos' v hw

theorem catalogue_count (n r : Nat) : (catalogue n r).length=binom n r := by
  induction n generalizing r with
  | zero => cases r <;> rfl
  | succ n ih => cases r <;> simp [catalogue,binom,ih]

theorem catalogue_nodup (n r : Nat) : (catalogue n r).Nodup := by
  induction n generalizing r with
  | zero => cases r <;> simp [catalogue]
  | succ n ih =>
    cases r with
    | zero => simp [catalogue]
    | succ r =>
      apply List.pairwise_append.mpr
      refine ⟨(ih r).map (1::·) (fun _ _ h he => h (List.cons.inj he).2),?_,?_⟩
      · apply (ih (r+1)).map bump
        intro a b hn h
        apply hn
        cases a <;> cases b <;> simp_all [bump]
      · intro a ha b hb hab
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
        obtain ⟨hl,_,hpos⟩ := (catalogue_spec n (r+1) v).mp hv
        cases v with
        | nil => simp at hl
        | cons s v =>
          have hp := hpos s (by simp)
          simp [bump] at hab; omega

def parts (q : Nat) (u : Nat → Int) : List Nat :=
  (List.range q).map fun i => (u i).toNat

private theorem sum_snoc (w : List Nat) (a : Nat) : (w++[a]).sum=w.sum+a := by
  induction w with
  | nil => simp
  | cons _ _ ih => simp [ih,Nat.add_assoc]

private theorem parts_sum (q : Nat) {u : Nat → Int} (h : ∀ i, 0≤u i) :
    ((parts q u).sum : Int)=total u q := by
  induction q with
  | zero => simp [parts,total]
  | succ q ih =>
    simp only [parts,List.range_succ,List.map_append,List.map_cons,List.map_nil,
      sum_snoc,Int.natCast_add,total]
    rw [Int.toNat_of_nonneg (h q)]
    exact congrArg (fun z : Int => z+u q) ih

theorem catalogue_encodes (p : Params) (w : List Nat) :
    w∈catalogue (p.m+1).toNat (p.q-1) ↔ ∃ u, Composition p u ∧ parts p.q u=w := by
  have hq := p.two
  have hm : ((p.m+1).toNat : Int)=p.m+1 := Int.toNat_of_nonneg (by have := p.mpos; omega)
  rw [catalogue_spec]
  constructor
  · rintro ⟨hlen,hs,hpos⟩
    have hlen' : w.length=p.q := by omega
    let u (i : Nat) : Int := (w[i%p.q]'(by rw [hlen']; exact Nat.mod_lt _ (by omega)) : Nat)
    have hu (i) : 1≤u i := by
      dsimp [u]
      have hmidx : i%p.q<w.length := by rw [hlen']; exact Nat.mod_lt _ (by omega)
      have := hpos _ (List.getElem_mem hmidx)
      omega
    have he : parts p.q u=w := by
      apply List.ext_getElem
      · simp [parts,hlen']
      · intro i hi hi'
        have hir : i<p.q := by omega
        simp [parts,u,Nat.mod_eq_of_lt hir]
    have hsum := parts_sum p.q (u:=u) (fun i => by have := hu i; omega)
    rw [he,hs] at hsum
    exact ⟨u,⟨hu,by intro i; simp [u],by omega⟩,he⟩
  · rintro ⟨u,hu,rfl⟩
    have hs := parts_sum p.q (u:=u) (fun i => by have := hu.1 i; omega)
    rw [hu.2.2] at hs
    refine ⟨by simp [parts]; omega,by omega,?_⟩
    intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    have := hu.1 i; omega

end Count

def word (p : Params) (x : Nat → Int) : List Nat :=
  Count.parts p.q (fun i => (gap x i+1)/p.b)

private theorem read_word {p : Params} {x : Nat → Int} {u : Nat → Int}
    (he : Encodes p x u) : word p x=Count.parts p.q u := by
  have h (i) : (gap x i+1)/p.b=u i := by
    rw [show gap x i+1=p.b*u i by have := he i; omega,
      Int.mul_ediv_cancel_left _ (by have := p.bpos; omega)]
  simp only [word,h]

def Rooted (p : Params) (x : Nat → Int) : Prop :=
  x 0=0 ∧ Packing p x ∧ Drift x p.q p.P

theorem rooted_catalogue (p : Params) (w : List Nat) :
    w∈Count.catalogue (p.m+1).toNat (p.q-1) ↔ ∃ x, Rooted p x ∧ word p x=w := by
  rw [Count.catalogue_encodes]
  constructor
  · rintro ⟨u,hc,hu⟩
    obtain ⟨x,h0,hx,hp,he⟩ := realize_composition hc
    exact ⟨x,⟨h0,hx,hp⟩,(read_word he).trans hu⟩
  · rintro ⟨x,⟨_,hx,hp⟩,hw⟩
    obtain ⟨u,hc,he⟩ := (periodic_rigidity (by have := p.two; omega) hp).mp ⟨hx,rfl⟩
    exact ⟨u,hc,(read_word he).symm.trans hw⟩

private theorem reduce_period {q : Nat} {f : Nat → Int} (hq : 0<q)
    (hp : ∀ i, f (i+q)=f i) (i : Nat) : f i=f (i%q) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hi : i<q
    · rw [Nat.mod_eq_of_lt hi]
    · have h := ih (i-q) (by omega)
      have hmod : i%q=(i-q)%q := by
        calc i%q = ((i-q)+q)%q := by congr 1; omega
             _ = _ := Nat.add_mod_right _ _
      have hs := hp (i-q)
      rw [show i-q+q=i by omega] at hs
      rw [hs,h,hmod]

theorem rooted_injective {p : Params} {x y : Nat → Int} (hx : Rooted p x)
    (hy : Rooted p y) (heq : word p x=word p y) : x=y := by
  have hq : 0<p.q := by have := p.two; omega
  obtain ⟨u,hcu,heu⟩ := (periodic_rigidity hq hx.2.2).mp ⟨hx.2.1,rfl⟩
  obtain ⟨v,hcv,hev⟩ := (periodic_rigidity hq hy.2.2).mp ⟨hy.2.1,rfl⟩
  rw [read_word heu,read_word hev] at heq
  have huv (i) : u i=v i := by
    rw [reduce_period hq hcu.2.1 i,reduce_period hq hcv.2.1 i]
    have hmem : i%p.q∈List.range p.q := List.mem_range.mpr (Nat.mod_lt _ hq)
    have hh := List.map_inj_left.mp heq (i%p.q) hmem
    have := hcu.1 (i%p.q); have := hcv.1 (i%p.q)
    change (u (i%p.q)).toNat=(v (i%p.q)).toNat at hh
    omega
  funext i
  induction i with
  | zero => exact hx.1.trans hy.1.symm
  | succ i ih =>
    have ha := heu i; have hb := hev i
    rw [huv] at ha; unfold gap at ha hb; omega

#print axioms packing_iff
#print axioms saturated_arc
#print axioms window_law
#print axioms defect_bound
#print axioms density_bound
#print axioms periodic_rigidity
#print axioms realize_composition
#print axioms first_band_structure
#print axioms circumference_band
#print axioms two_spectrum
#print axioms second_shape
#print axioms Count.catalogue_encodes
#print axioms Count.catalogue_count
#print axioms Count.catalogue_nodup
#print axioms rooted_catalogue
#print axioms rooted_injective

end Nonmixed
