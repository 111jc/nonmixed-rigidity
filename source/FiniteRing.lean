import Rigidity

/-! Model audit for the companion paper by 梁家聪.
Check the literal finite ring against the ordered periodic-lift model.
The equivalence proof uses no density, gap, or extremality theorem. -/
namespace Nonmixed.FiniteRing

def Ordered {n : Nat} (c : Fin n → Int) (L : Int) : Prop :=
  (∀ i, 0 ≤ c i ∧ c i < L) ∧ (∀ i j, i.val < j.val → c i < c j)

/-- Distinct (center, tile-site) pairs occupy distinct residues. This also
checks self-collision when a tile wraps around a small circle. -/
def DisjointMod (p : Params) {n : Nat} (c : Fin n → Int) (L : Int) : Prop :=
  ∀ i j u v, Tile p u → Tile p v →
    (c i + u) % L = (c j + v) % L → i = j ∧ u = v

def HasFinite (p : Params) (n : Nat) (L : Int) : Prop :=
  ∃ c : Fin n → Int, Ordered c L ∧ DisjointMod p c L

def idx {n : Nat} (hn : 0 < n) (i : Nat) : Fin n :=
  ⟨i % n, Nat.mod_lt _ hn⟩

def lift {n : Nat} (hn : 0 < n) (c : Fin n → Int) (L : Int) (i : Nat) : Int :=
  ((i/n : Nat) : Int)*L + c (idx hn i)

theorem lift_drift {n : Nat} (hn : 0 < n) (c : Fin n → Int) (L : Int) :
    Drift (lift hn c L) n L := by
  intro i
  have hi : idx hn (i+n) = idx hn i := Fin.ext (Nat.add_mod_right _ _)
  simp only [lift,hi,Nat.add_div_right i hn,Int.natCast_succ,Int.add_mul,Int.one_mul]
  omega

private theorem lift_base {n : Nat} (hn : 0<n) (c : Fin n → Int) (L : Int) (i : Fin n) :
    lift hn c L i.val=c i := by
  have he : idx hn i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp [lift,Nat.div_eq_of_lt i.isLt,he]

private theorem lift_site_mod {n : Nat} (hn : 0<n) (c : Fin n → Int) (L : Int)
    (i : Nat) (t : Int) : (lift hn c L i+t)%L=(c (idx hn i)+t)%L := by
  rw [show lift hn c L i+t=(c (idx hn i)+t)+((i/n : Nat) : Int)*L by
    unfold lift; omega, Int.add_mul_emod_self]

private theorem lift_strict {n : Nat} (hn : 0<n) {c : Fin n → Int} {L : Int}
    (hL : 0<L) (hc : Ordered c L) {i j : Nat} (hij : i<j) :
    lift hn c L i < lift hn c L j := by
  have hquot : i/n ≤ j/n := (Nat.le_div_iff_mul_le hn).mpr
    (Nat.le_trans (Nat.div_mul_le_self i n) (by omega))
  by_cases h : i/n=j/n
  · have hi := Nat.mod_add_div i n
    rw [h] at hi
    have hj := Nat.mod_add_div j n
    have hres : (idx hn i).val < (idx hn j).val := by dsimp [idx]; omega
    have horder := hc.2 _ _ hres
    simp only [lift,h]
    omega
  · have hsep : ((i/n : Nat) : Int)+1 ≤ ((j/n : Nat) : Int) := by omega
    have hm := Int.mul_le_mul_of_nonneg_right hsep (Int.le_of_lt hL)
    rw [Int.add_mul,Int.one_mul] at hm
    have hi := (hc.1 (idx hn i)).2
    have hj := (hc.1 (idx hn j)).1
    unfold lift
    omega

private theorem repeats {x : Nat → Int} {L : Int} {n : Nat} (hp : Drift x n L)
    (i a : Nat) : x (i+a*n)=x i+(a : Int)*L := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,hp,ih]
    simp [Int.add_mul,Int.add_assoc]

private theorem injected_sites {p : Params} {x : Nat → Int} (hp : Packing p x)
    {i j : Nat} {u v : Int} (hu : Tile p u) (hv : Tile p v)
    (he : x i+u=x j+v) : i=j ∧ u=v := by
  by_cases hij : i<j
  · exact False.elim ((hp i j hij).2 u v hu hv he)
  by_cases hji : j<i
  · exact False.elim ((hp j i hji).2 v u hv hu he.symm)
  have heq : i=j := by omega
  subst j; exact ⟨rfl,by omega⟩

private theorem tile_nonneg {p : Params} {a : Int} (h : Tile p a) : 0≤a := by
  rcases h with h | ⟨j,hj,_,rfl⟩
  · exact h.1
  · have := Int.mul_nonneg (show 0≤j by omega) (Int.le_of_lt p.bpos)
    have := p.kpos
    omega

private theorem common_site {s t L : Int} (hs : 0≤s) (ht : 0≤t) (hL : 0<L)
    (h : s%L=t%L) : ∃ a b : Nat, s+(a : Int)*L=t+(b : Int)*L := by
  refine ⟨(t/L).toNat,(s/L).toNat,?_⟩
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg ht (by omega)),
    Int.toNat_of_nonneg (Int.ediv_nonneg hs (by omega))]
  have := Int.emod_add_ediv' s L
  have := Int.emod_add_ediv' t L
  omega

/-- For each specified ordered list of centers, literal disjoint residues
are equivalent to disjoint translates throughout its periodic lift. -/
theorem placement_iff {p : Params} {n : Nat} (hn : 0<n) {c : Fin n → Int} {L : Int}
    (hL : 0<L) (hc : Ordered c L) :
    DisjointMod p c L ↔ Packing p (lift hn c L) := by
  constructor
  · intro hm i j hij
    have hinc := lift_strict hn hL hc hij
    refine ⟨hinc,?_⟩
    intro u v hu hv he
    have h := congrArg (fun z : Int => z%L) he
    change (lift hn c L i+u)%L=(lift hn c L j+v)%L at h
    rw [lift_site_mod,lift_site_mod] at h
    have huv := (hm _ _ _ _ hu hv h).2
    omega
  · intro hp i j u v hu hv he
    obtain ⟨a,b,hab⟩ := common_site
      (show 0≤c i+u by have := (hc.1 i).1; have := tile_nonneg hu; omega)
      (show 0≤c j+v by have := (hc.1 j).1; have := tile_nonneg hv; omega) hL he
    have hit : lift hn c L (i.val+a*n)+u = lift hn c L (j.val+b*n)+v := by
      rw [repeats (lift_drift hn c L),repeats (lift_drift hn c L),
        lift_base,lift_base]
      omega
    obtain ⟨heq,huv⟩ := injected_sites hp hu hv hit
    have hr := congrArg (fun k : Nat => k%n) heq
    change (i.val+a*n)%n=(j.val+b*n)%n at hr
    exact ⟨Fin.ext (by simpa [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using hr),huv⟩

/-- The residue list obtained from any periodic packing reconstructs every
center after translation of the first center to zero. -/
theorem lift_recovers {x : Nat → Int} {n : Nat} {L : Int} (hn : 0<n)
    (hp : Drift x n L) (i : Nat) :
    lift hn (fun r => x r.val-x 0) L i=x i-x 0 := by
  have hx := repeats hp (i%n) (i/n)
  have hdecomp : i%n+(i/n)*n=i := by simpa [Nat.mul_comm] using Nat.mod_add_div i n
  rw [hdecomp] at hx; simp only [lift,idx]; omega

theorem finite_iff_periodic {p : Params} {n : Nat} {L : Int} (hn : 0<n) (hL : 0<L) :
    HasFinite p n L ↔ ∃ x, Packing p x ∧ Drift x n L := by
  constructor
  · rintro ⟨c,hc,hm⟩
    exact ⟨lift hn c L,(placement_iff hn hL hc).mp hm,lift_drift hn c L⟩
  · rintro ⟨x,hx,hp⟩
    let c (r : Fin n) := x r.val-x 0
    have hc : Ordered c L := by
      constructor
      · intro r
        have htop := (hx r.val n r.isLt).1
        have hend : x n=x 0+L := by simpa using hp 0
        dsimp [c]
        refine ⟨?_,by omega⟩
        by_cases hr : r.val=0
        · simp [hr]
        · have := (hx 0 r.val (by omega)).1; omega
      · intro r s h
        have := (hx _ _ h).1; dsimp [c]; omega
    refine ⟨c,hc,(placement_iff hn hL hc).mpr ?_⟩
    have hrec (i) : lift hn c L i=x i-x 0 := lift_recovers hn hp i
    intro i j hij
    rw [hrec,hrec]
    have hpair := hx i j hij
    refine ⟨by have := hpair.1; omega,?_⟩
    intro u v hu hv he
    exact hpair.2 u v hu hv (by omega)

theorem finite_band {p : Params} {L : Int} (hq : 3≤p.q) (hL : 0<L) (hband : L<p.P+p.b) :
    HasFinite p p.q L ↔ L=p.P ∨ L=p.P+(p.b-1) := by
  exact (finite_iff_periodic (by omega) hL).trans (circumference_band hq hband)

theorem finite_two {p : Params} {L : Int} (hq : p.q=2) (hL : 0<L) :
    HasFinite p p.q L ↔ p.P≤L := by
  exact (finite_iff_periodic (by omega) hL).trans (two_spectrum hq)

theorem finite_extremizers {p : Params} {n : Nat} (hn : 0<n) {L : Int}
    {c : Fin n → Int} (hL : 0<L) (hc : Ordered c L) :
    (DisjointMod p c L ∧ (n : Int)*p.P=(p.q : Int)*L) ↔
      ∃ u, Composition p u ∧ Encodes p (lift hn c L) u := by
  rw [placement_iff hn hL hc]
  exact periodic_rigidity hn (lift_drift hn c L)

theorem qpos (p : Params) : 0<p.q := by have := p.two; omega
private theorem ppos (p : Params) : 0<p.P := by
  have := p.period_eq; have := p.kpos; have := p.b_le_H; have := p.bpos; omega

/-- At the second circumference, after a single cyclic change of origin the
residues are exactly t*(b-1), for t = 0,...,q-1. -/
theorem finite_second_shape {p : Params} (hq : 3≤p.q) {L : Int}
    (he : L=p.P+(p.b-1)) {c : Fin p.q → Int} (hc : Ordered c L) (hm : DisjointMod p c L) :
    ∃ a, a<p.q ∧ ∀ t, t<p.q →
      c (idx (qpos p) (a+1+t))%L=(c (idx (qpos p) (a+1))+(t : Int)*(p.b-1))%L := by
  subst L
  have hL : 0<p.P+(p.b-1) := by have := ppos p; have := p.bpos; omega
  have hpack := (placement_iff (qpos p) hL hc).mp hm
  obtain ⟨a,ha,_,hs⟩ := second_shape hq hpack (lift_drift (qpos p) c _)
  refine ⟨a,ha,?_⟩
  intro t ht
  have hfirst := lift_site_mod (qpos p) c (p.P+(p.b-1)) (a+1+t) 0
  simp only [Int.add_zero] at hfirst
  rw [← hfirst,hs t ht,lift_site_mod]

/-- A sorted list represents a rooted finite packing precisely when its first
site is zero, all sites lie in the fundamental interval, and the tiles fit. -/
def AtRoot (p : Params) (c : Fin p.q → Int) : Prop :=
  Ordered c p.P ∧ c ⟨0,qpos p⟩=0 ∧ DisjointMod p c p.P

private theorem atRoot_lift {p : Params} {c : Fin p.q → Int} (hc : AtRoot p c) :
    Rooted p (lift (qpos p) c p.P) :=
  ⟨(lift_base (qpos p) c p.P ⟨0,qpos p⟩).trans hc.2.1,
   (placement_iff (qpos p) (ppos p) hc.1).mp hc.2.2,lift_drift (qpos p) c p.P⟩

private theorem realize_atRoot {p : Params} {x : Nat → Int} (hx : Rooted p x) :
    ∃ c : Fin p.q → Int, AtRoot p c ∧ lift (qpos p) c p.P=x := by
  let c (r : Fin p.q) := x r.val
  have hr : lift (qpos p) c p.P=x := by
    funext i
    simpa [c,hx.1] using lift_recovers (qpos p) hx.2.2 i
  have hc : Ordered c p.P := by
    constructor
    · intro r
      have htop := (hx.2.1 r.val p.q r.isLt).1
      have he : x p.q=p.P := by simpa [hx.1] using hx.2.2 0
      dsimp [c]; refine ⟨?_,by omega⟩
      by_cases hz : r.val=0
      · simp [hz,hx.1]
      · have h := (hx.2.1 0 r.val (by omega)).1; rw [hx.1] at h; omega
    · intro i j hij
      exact (hx.2.1 _ _ hij).1
  exact ⟨c,⟨hc,hx.1,(placement_iff (qpos p) (ppos p) hc).mpr (by rw [hr]; exact hx.2.1)⟩,hr⟩

/-- The original duplicate-free Pascal catalogue is exhaustive for literal
rooted residue lists, with exactly one such list per occurring word. -/
theorem finite_rooted_catalogue (p : Params) (w : List Nat) :
    w∈Count.catalogue (p.m+1).toNat (p.q-1) ↔
    ∃ c : Fin p.q → Int, AtRoot p c ∧ word p (lift (qpos p) c p.P)=w := by
  rw [rooted_catalogue]
  constructor
  · rintro ⟨x,hx,hw⟩
    obtain ⟨c,hc,he⟩ := realize_atRoot hx
    exact ⟨c,hc,by rwa [he]⟩
  · rintro ⟨c,hc,hw⟩
    exact ⟨_,atRoot_lift hc,hw⟩

theorem finite_rooted_injective {p : Params} {c d : Fin p.q → Int}
    (hc : AtRoot p c) (hd : AtRoot p d)
    (he : word p (lift (qpos p) c p.P)=word p (lift (qpos p) d p.P)) : c=d := by
  have hf := rooted_injective (atRoot_lift hc) (atRoot_lift hd) he
  funext i
  exact (lift_base (qpos p) c p.P i).symm.trans ((congrFun hf i.val).trans
    (lift_base (qpos p) d p.P i))

#print axioms placement_iff
#print axioms lift_recovers
#print axioms finite_iff_periodic
#print axioms finite_band
#print axioms finite_two
#print axioms finite_extremizers
#print axioms finite_second_shape
#print axioms finite_rooted_catalogue
#print axioms finite_rooted_injective

end Nonmixed.FiniteRing
