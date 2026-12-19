import Mathlib
import Target

private def A4EA1.conv {d : ℕ} (a f : (Fin d → ZMod 2) → ZMod 2) : (Fin d → ZMod 2) → ZMod 2 :=
  fun v => Finset.univ.sum fun w => a w * f (v + w)

private def A4EA1.eps {d : ℕ} (a : (Fin d → ZMod 2) → ZMod 2) : ZMod 2 :=
  Finset.univ.sum a

private def A4EA1.phi {d : ℕ} (j : Fin d) (a : (Fin d → ZMod 2) → ZMod 2) : ZMod 2 :=
  Finset.univ.sum fun w => a w * w j

private lemma A4EA1.zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  revert x; decide

private lemma A4EA1.zmod2_mul_self (x : ZMod 2) : x * x = x := by
  revert x; decide

private lemma A4EA1.zmod2_neg (x : ZMod 2) : -x = x := by
  revert x; decide

private lemma A4EA1.zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

private lemma A4EA1.vec_add_self {d : ℕ} (v : Fin d → ZMod 2) : v + v = 0 := by
  funext i
  exact A4EA1.zmod2_add_self (v i)

private lemma A4EA1.conv_add {d : ℕ} (a f g : (Fin d → ZMod 2) → ZMod 2) :
    A4EA1.conv a (f + g) = A4EA1.conv a f + A4EA1.conv a g := by
  funext v
  simp only [A4EA1.conv, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma A4EA1.conv_comm {d : ℕ} (a f : (Fin d → ZMod 2) → ZMod 2) :
    A4EA1.conv a f = A4EA1.conv f a := by
  funext v
  simp only [A4EA1.conv]
  refine Fintype.sum_equiv (Equiv.addLeft v) _ _ fun w => ?_
  change a w * f (v + w) = f (v + w) * a (v + (v + w))
  have h : v + (v + w) = w := by
    rw [← add_assoc, A4EA1.vec_add_self, zero_add]
  rw [h, mul_comm]

private lemma A4EA1.conv_assoc {d : ℕ} (a b f : (Fin d → ZMod 2) → ZMod 2) :
    A4EA1.conv (A4EA1.conv a b) f = A4EA1.conv a (A4EA1.conv b f) := by
  funext v
  simp only [A4EA1.conv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Fintype.sum_equiv (Equiv.addLeft u) _ _ fun w => ?_
  change a u * b (w + u) * f (v + w) = a u * (b (u + w) * f (v + u + (u + w)))
  have h1 : v + u + (u + w) = v + w := by
    rw [add_assoc v u (u + w), ← add_assoc u u w, A4EA1.vec_add_self, zero_add]
  rw [h1, add_comm w u, mul_assoc]

private lemma A4EA1.conv_self_eq_zero {d : ℕ} (a : (Fin d → ZMod 2) → ZMod 2)
    (heps : A4EA1.eps a = 0) : A4EA1.conv a a = 0 := by
  funext v
  simp only [A4EA1.conv, Pi.zero_apply]
  by_cases hv : v = 0
  · subst hv
    simp only [zero_add, A4EA1.zmod2_mul_self]
    exact heps
  · have hex : ∃ i : Fin d, v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    rcases hex with ⟨i₀, hi₀⟩
    have hi₀1 : v i₀ = 1 := by
      rcases A4EA1.zmod2_eq_zero_or_one (v i₀) with h | h
      · exact absurd h hi₀
      · exact h
    let S0 : Finset (Fin d → ZMod 2) := Finset.univ.filter (fun w => w i₀ = 0)
    let S1 : Finset (Fin d → ZMod 2) := Finset.univ.filter (fun w => w i₀ = 1)
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro w hw0 hw1
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hw0 hw1
      rw [hw0] at hw1
      exact absurd hw1 (by decide)
    have hunion : S0 ∪ S1 = Finset.univ := by
      ext w
      simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact A4EA1.zmod2_eq_zero_or_one (w i₀)
    rw [← hunion, Finset.sum_union hdisj]
    have hbij : Finset.sum S1 (fun w => a w * a (v + w)) =
        Finset.sum S0 (fun w => a w * a (v + w)) := by
      refine Finset.sum_bij (fun w _ => v + w) ?_ ?_ ?_ ?_
      · intro w hw
        simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        simp [Pi.add_apply, hi₀1, hw, A4EA1.zmod2_add_self]
      · intro w₁ _ w₂ _ h
        exact add_left_cancel h
      · intro w hw
        refine ⟨v + w, ?_, ?_⟩
        · simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          simp [Pi.add_apply, hi₀1, hw]
        · rw [← add_assoc, A4EA1.vec_add_self, zero_add]
      · intro w _
        have h : v + (v + w) = w := by rw [← add_assoc, A4EA1.vec_add_self, zero_add]
        rw [h, mul_comm]
    rw [hbij]
    exact A4EA1.zmod2_add_self _

private def A4EA1.f0 {d : ℕ} (f : (Fin (d + 1) → ZMod 2) → ZMod 2) : (Fin d → ZMod 2) → ZMod 2 :=
  fun w => f (Fin.cons 0 w)

private def A4EA1.f1 {d : ℕ} (f : (Fin (d + 1) → ZMod 2) → ZMod 2) : (Fin d → ZMod 2) → ZMod 2 :=
  fun w => f (Fin.cons 1 w)

private def A4EA1.proj {d : ℕ} (f : (Fin (d + 1) → ZMod 2) → ZMod 2) : (Fin d → ZMod 2) → ZMod 2 :=
  A4EA1.f0 f + A4EA1.f1 f

private lemma A4EA1.sum_succ {d : ℕ} (g : (Fin (d + 1) → ZMod 2) → ZMod 2) :
    (Finset.univ.sum g) =
      (Finset.univ.sum fun w : Fin d → ZMod 2 => g (Fin.cons 0 w)) +
      (Finset.univ.sum fun w : Fin d → ZMod 2 => g (Fin.cons 1 w)) := by
  let e : (ZMod 2 × (Fin d → ZMod 2)) ≃ (Fin (d + 1) → ZMod 2) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun v => (v 0, fun i => v i.succ)
      left_inv := fun ⟨b, w⟩ => by ext <;> simp
      right_inv := fun v => by
        funext i
        refine Fin.cases ?_ ?_ i <;> simp }
  rw [← Fintype.sum_equiv e (fun p => g (e p)) g (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  have h2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [h2, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  rfl

private lemma A4EA1.cons_add {d : ℕ} (b₁ b₂ : ZMod 2) (w₁ w₂ : Fin d → ZMod 2) :
    (Fin.cons b₁ w₁ : Fin (d + 1) → ZMod 2) + (Fin.cons b₂ w₂ : Fin (d + 1) → ZMod 2) =
      (Fin.cons (b₁ + b₂) (w₁ + w₂) : Fin (d + 1) → ZMod 2) := by
  funext i
  refine Fin.cases ?_ ?_ i <;> simp

private lemma A4EA1.conv_f0 {d : ℕ} (a f : (Fin (d + 1) → ZMod 2) → ZMod 2) :
    A4EA1.f0 (A4EA1.conv a f) =
      A4EA1.conv (A4EA1.f0 a) (A4EA1.f0 f) + A4EA1.conv (A4EA1.f1 a) (A4EA1.f1 f) := by
  funext v
  simp only [A4EA1.f0, A4EA1.f1, A4EA1.conv, Pi.add_apply]
  rw [A4EA1.sum_succ]
  simp only [A4EA1.cons_add, zero_add]

private lemma A4EA1.conv_f1 {d : ℕ} (a f : (Fin (d + 1) → ZMod 2) → ZMod 2) :
    A4EA1.f1 (A4EA1.conv a f) =
      A4EA1.conv (A4EA1.f0 a) (A4EA1.f1 f) + A4EA1.conv (A4EA1.f1 a) (A4EA1.f0 f) := by
  funext v
  simp only [A4EA1.f0, A4EA1.f1, A4EA1.conv, Pi.add_apply]
  rw [A4EA1.sum_succ]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  simp only [A4EA1.cons_add, add_zero, h11]

private lemma A4EA1.conv_proj {d : ℕ} (a f : (Fin (d + 1) → ZMod 2) → ZMod 2) :
    A4EA1.proj (A4EA1.conv a f) = A4EA1.conv (A4EA1.proj a) (A4EA1.proj f) := by
  rw [A4EA1.proj, A4EA1.conv_f0, A4EA1.conv_f1, A4EA1.proj, A4EA1.proj]
  rw [A4EA1.conv_add, A4EA1.conv_comm (A4EA1.f0 a + A4EA1.f1 a) (A4EA1.f0 f), A4EA1.conv_add,
      A4EA1.conv_comm (A4EA1.f0 a + A4EA1.f1 a) (A4EA1.f1 f), A4EA1.conv_add]
  rw [A4EA1.conv_comm (A4EA1.f0 f), A4EA1.conv_comm (A4EA1.f0 f),
      A4EA1.conv_comm (A4EA1.f1 f), A4EA1.conv_comm (A4EA1.f1 f)]
  abel

private lemma A4EA1.conv_f1_alt {d : ℕ} (a f : (Fin (d + 1) → ZMod 2) → ZMod 2) :
    A4EA1.f1 (A4EA1.conv a f) =
      A4EA1.conv (A4EA1.proj a) (A4EA1.f1 f) + A4EA1.conv (A4EA1.f1 a) (A4EA1.proj f) := by
  rw [A4EA1.conv_f1, A4EA1.proj, A4EA1.proj]
  rw [A4EA1.conv_comm (A4EA1.f0 a + A4EA1.f1 a), A4EA1.conv_add, A4EA1.conv_comm (A4EA1.f1 f),
      A4EA1.conv_comm (A4EA1.f1 f), A4EA1.conv_add]
  funext v
  simp only [Pi.add_apply]
  ring_nf
  rw [show (2 : ZMod 2) = 0 from by decide]
  ring

private lemma A4EA1.eps_proj {d : ℕ} (a : (Fin (d + 1) → ZMod 2) → ZMod 2) :
    A4EA1.eps (A4EA1.proj a) = A4EA1.eps a := by
  unfold A4EA1.eps A4EA1.proj A4EA1.f0 A4EA1.f1
  rw [A4EA1.sum_succ]
  exact Finset.sum_add_distrib

private lemma A4EA1.phi_proj {d : ℕ} (j : Fin d) (a : (Fin (d + 1) → ZMod 2) → ZMod 2) :
    A4EA1.phi j (A4EA1.proj a) = A4EA1.phi j.succ a := by
  simp only [A4EA1.phi, A4EA1.proj, A4EA1.f0, A4EA1.f1, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [A4EA1.sum_succ]
  simp

private lemma A4EA1.eps_f1 {d : ℕ} (a : (Fin (d + 1) → ZMod 2) → ZMod 2) :
    A4EA1.eps (A4EA1.f1 a) = A4EA1.phi 0 a := by
  unfold A4EA1.eps A4EA1.phi A4EA1.f1
  rw [A4EA1.sum_succ]
  simp

private lemma A4EA1.not_ker_sub_range :
    ∀ d : ℕ, 1 ≤ d →
      ∀ a : (Fin d → ZMod 2) → ZMod 2,
        A4EA1.eps a = 0 →
        (∀ j : Fin d, A4EA1.phi j a = 0) →
        ¬ (∀ f : (Fin d → ZMod 2) → ZMod 2, A4EA1.conv a f = 0 → ∃ g, A4EA1.conv a g = f) := by
  intro d hd
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hd0 : d = 0
    · subst hd0
      intro a heps hphi hsurj
      have ha1 : a (fun _ => 1) = 0 := by
        have h0 := hphi 0
        simp only [A4EA1.phi] at h0
        have huniv : (Finset.univ : Finset (Fin 1 → ZMod 2)) = {fun _ => 0, fun _ => 1} := by decide
        rw [huniv, Finset.sum_pair (by decide : (fun _ : Fin 1 => (0 : ZMod 2)) ≠ fun _ => 1)] at h0
        simpa using h0
      have ha0 : a (fun _ => 0) = 0 := by
        simp only [A4EA1.eps] at heps
        have huniv : (Finset.univ : Finset (Fin 1 → ZMod 2)) = {fun _ => 0, fun _ => 1} := by decide
        rw [huniv, Finset.sum_pair (by decide : (fun _ : Fin 1 => (0 : ZMod 2)) ≠ fun _ => 1)] at heps
        rw [ha1, add_zero] at heps
        exact heps
      have ha : a = 0 := by
        funext v
        have hv : v = (fun _ => 0) ∨ v = (fun _ => 1) := by
          rcases A4EA1.zmod2_eq_zero_or_one (v 0) with h | h
          · left; funext i; fin_cases i; exact h
          · right; funext i; fin_cases i; exact h
        rcases hv with rfl | rfl
        · exact ha0
        · exact ha1
      have hconv0 : ∀ g, A4EA1.conv a g = 0 := by
        intro g; funext v; simp [A4EA1.conv, ha]
      rcases hsurj (fun _ => 1) (hconv0 _) with ⟨g, hg⟩
      rw [hconv0 g] at hg
      have hcontra := congrFun hg (fun _ => 0)
      exact absurd hcontra (by decide)
    · have hd1 : 1 ≤ d := by omega
      intro a heps hphi hsurj
      refine ih hd1 (A4EA1.proj a) ?_ ?_ ?_
      · rw [A4EA1.eps_proj]; exact heps
      · intro j; rw [A4EA1.phi_proj]; exact hphi j.succ
      · intro u hu
        have hstep : ∀ w : (Fin d → ZMod 2) → ZMod 2, A4EA1.conv (A4EA1.proj a) w = 0 →
            ∃ g : (Fin (d + 1) → ZMod 2) → ZMod 2,
              A4EA1.conv (A4EA1.proj a) (A4EA1.proj g) = 0 ∧
              A4EA1.conv (A4EA1.proj a) (A4EA1.f1 g) + A4EA1.conv (A4EA1.f1 a) (A4EA1.proj g) = w := by
          intro w hw
          let tw : (Fin (d + 1) → ZMod 2) → ZMod 2 := fun v => w (fun i => v i.succ)
          have htw0 : A4EA1.f0 tw = w := rfl
          have htw1 : A4EA1.f1 tw = w := rfl
          have htwp : A4EA1.proj tw = 0 := by
            funext x
            simp only [A4EA1.proj, htw0, htw1, Pi.add_apply, Pi.zero_apply]
            exact A4EA1.zmod2_add_self _
          have hatw : A4EA1.conv a tw = 0 := by
            have hp : A4EA1.proj (A4EA1.conv a tw) = 0 := by
              rw [A4EA1.conv_proj, htwp]
              funext x; simp [A4EA1.conv]
            have h1 : A4EA1.f1 (A4EA1.conv a tw) = 0 := by
              rw [A4EA1.conv_f1_alt, htw1, htwp, hw]
              funext x; simp [A4EA1.conv]
            have h0 : A4EA1.f0 (A4EA1.conv a tw) = 0 := by
              funext x
              have hpx := congrFun hp x
              have h1x := congrFun h1 x
              simp only [A4EA1.proj, Pi.add_apply, Pi.zero_apply] at hpx h1x ⊢
              rw [h1x, add_zero] at hpx
              exact hpx
            funext v
            have hv : v = Fin.cons (v 0) (fun i => v i.succ) := by
              funext i; refine Fin.cases ?_ ?_ i <;> simp
            rw [hv]
            rcases A4EA1.zmod2_eq_zero_or_one (v 0) with hb | hb <;> rw [hb]
            · exact congrFun h0 _
            · exact congrFun h1 _
          rcases hsurj tw hatw with ⟨g, hg⟩
          refine ⟨g, ?_, ?_⟩
          · rw [← A4EA1.conv_proj, hg, htwp]
          · rw [← A4EA1.conv_f1_alt, hg, htw1]
        rcases hstep u hu with ⟨g, hgp, hgu⟩
        rcases hstep (A4EA1.proj g) hgp with ⟨g', _, hgg'⟩
        refine ⟨A4EA1.f1 g + A4EA1.conv (A4EA1.f1 a) (A4EA1.f1 g'), ?_⟩
        rw [A4EA1.conv_add, ← A4EA1.conv_assoc, A4EA1.conv_comm (A4EA1.proj a) (A4EA1.f1 a),
            A4EA1.conv_assoc]
        have hgam2 : A4EA1.conv (A4EA1.f1 a) (A4EA1.f1 a) = 0 := by
          apply A4EA1.conv_self_eq_zero
          rw [A4EA1.eps_f1]
          exact hphi 0
        have hsub : A4EA1.conv (A4EA1.f1 a) (A4EA1.proj g) =
            A4EA1.conv (A4EA1.f1 a) (A4EA1.conv (A4EA1.proj a) (A4EA1.f1 g')) := by
          rw [← hgg', A4EA1.conv_add, ← A4EA1.conv_assoc (A4EA1.f1 a) (A4EA1.f1 a), hgam2]
          funext x
          simp [A4EA1.conv]
        rw [← hsub, hgu]

theorem wishpool_solution : wishpool_target_prop := by
  intro N n C vertexOrder hN hdiv hall1
  dsimp only
  let Q := (Fin N → ZMod 2) ⧸ C
  have h4N : 4 ∣ N := by
    have h := hdiv (fun _ => 1) hall1
    have hcard : (Finset.univ.filter (fun i : Fin N => (1 : ZMod 2) ≠ 0)).card = N := by
      simp
    rwa [hcard] at h
  have hN0 : (N : ZMod 2) = 0 := by
    obtain ⟨k, hk⟩ := h4N
    rw [hk]
    simp [show (4 : ZMod 2) = 0 from by decide]
  set d := Module.finrank (ZMod 2) Q
  have hd1 : 1 ≤ d := by
    have hne : (Submodule.Quotient.mk (fun j : Fin N => if j = ⟨0, hN⟩ then (1 : ZMod 2) else 0) : Q) ≠ 0 := by
      intro h0
      rw [Submodule.Quotient.mk_eq_zero] at h0
      have h4 := hdiv _ h0
      have hcard : (Finset.univ.filter (fun i : Fin N => (if i = ⟨0, hN⟩ then (1 : ZMod 2) else 0) ≠ 0)).card = 1 := by
        have hfilt : (Finset.univ.filter (fun i : Fin N => (if i = ⟨0, hN⟩ then (1 : ZMod 2) else 0) ≠ 0)) = {⟨0, hN⟩} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          by_cases hi : i = ⟨0, hN⟩ <;> simp [hi]
        rw [hfilt, Finset.card_singleton]
      rw [hcard] at h4
      omega
    have hpos : 0 < Module.finrank (ZMod 2) Q := by
      by_contra h0
      push Not at h0
      have h0' : Module.finrank (ZMod 2) Q = 0 := Nat.le_zero.mp h0
      have : Subsingleton Q := Module.finrank_zero_iff.mp h0'
      exact hne (Subsingleton.elim _ _)
    omega
  let eqQ : Q ≃ₗ[ZMod 2] (Fin d → ZMod 2) :=
    (Module.finBasis (ZMod 2) Q).equivFun
  have hn : n = 2 ^ d := by
    have h1 : Fintype.card Q = Fintype.card (Fin n) := Fintype.card_congr vertexOrder
    have h2 : Fintype.card Q = Fintype.card (Fin d → ZMod 2) := Fintype.card_congr eqQ.toEquiv
    simp only [Fintype.card_fin, Fintype.card_fun, ZMod.card] at h1 h2
    omega
  let dir (i : Fin N) : Fin d → ZMod 2 :=
    eqQ (Submodule.mkQ C (fun j : Fin N => if j = i then (1 : ZMod 2) else 0))
  let a : (Fin d → ZMod 2) → ZMod 2 :=
    fun w => Finset.univ.sum fun i : Fin N => if dir i = w then (1 : ZMod 2) else 0
  have heps : A4EA1.eps a = 0 := by
    simp only [A4EA1.eps, a]
    rw [Finset.sum_comm]
    simp [hN0]
  have hphi : ∀ j : Fin d, A4EA1.phi j a = 0 := by
    intro j
    simp only [A4EA1.phi, a, Finset.sum_mul]
    rw [Finset.sum_comm]
    have h1 : (Finset.univ.sum fun i : Fin N => Finset.univ.sum fun w : Fin d → ZMod 2 =>
        (if dir i = w then (1 : ZMod 2) else 0) * w j) =
        Finset.univ.sum fun i : Fin N => dir i j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    rw [h1]
    have hsum_dir : (Finset.univ.sum fun i : Fin N => dir i) = 0 := by
      simp only [dir, ← map_sum]
      have hq : (Submodule.mkQ C (Finset.univ.sum fun i : Fin N =>
          (fun j : Fin N => if j = i then (1 : ZMod 2) else 0)) : Q) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        have heq : (Finset.univ.sum fun i : Fin N => (fun j : Fin N => if j = i then (1 : ZMod 2) else 0)) =
            (fun _ => 1) := by
          funext j
          simp
        rw [heq]
        exact hall1
      rw [hq, map_zero]
    have hj := congrFun hsum_dir j
    simpa [Finset.sum_apply] using hj
  let L : Matrix (Fin n) (Fin n) (ZMod 2) :=
    Matrix.of fun u v =>
      (if u = v then (N : ZMod 2) else 0) -
        Finset.univ.sum (fun i : Fin N =>
          if v = vertexOrder (vertexOrder.symm u +
            Submodule.Quotient.mk (fun j : Fin N => if j = i then 1 else 0)) then 1 else 0)
  let σ : (Fin d → ZMod 2) ≃ Fin n := eqQ.symm.toEquiv.trans vertexOrder
  let T : ((Fin d → ZMod 2) → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ.symm
  let convLin : ((Fin d → ZMod 2) → ZMod 2) →ₗ[ZMod 2] ((Fin d → ZMod 2) → ZMod 2) :=
    { toFun := A4EA1.conv a
      map_add' := fun f g => A4EA1.conv_add a f g
      map_smul' := fun c f => by
        funext v
        simp only [A4EA1.conv, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => by ring }
  have hconj : L.mulVecLin = T.toLinearMap.comp (convLin.comp T.symm.toLinearMap) := by
    apply LinearMap.ext
    intro f
    funext u
    change L.mulVec f u = T (convLin (T.symm f)) u
    have hL : L.mulVec f u =
        Finset.univ.sum fun i : Fin N => f (σ (σ.symm u + dir i)) := by
      simp only [Matrix.mulVec, dotProduct, L, Matrix.of_apply, hN0, ite_self, zero_sub,
        A4EA1.zmod2_neg, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have htarget : vertexOrder (vertexOrder.symm u +
          Submodule.Quotient.mk (fun j : Fin N => if j = i then (1 : ZMod 2) else 0)) =
          σ (σ.symm u + dir i) := by
        simp only [σ, Equiv.trans_apply, Equiv.symm_trans_apply, LinearEquiv.coe_toEquiv,
          LinearEquiv.coe_toEquiv_symm, dir, Submodule.mkQ_apply, map_add,
          LinearEquiv.symm_symm, LinearEquiv.symm_apply_apply]
        congr 1
        change vertexOrder.symm u + _ = eqQ.symm (eqQ (vertexOrder.symm u)) + _
        rw [eqQ.symm_apply_apply]
      rw [htarget]
      simp
    have hR : T (convLin (T.symm f)) u =
        Finset.univ.sum fun i : Fin N => f (σ (σ.symm u + dir i)) := by
      change A4EA1.conv a (fun w => f (σ w)) (σ.symm u) = _
      simp only [A4EA1.conv, a, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    rw [hL, hR]
  have hrank_eq : L.rank = Module.finrank (ZMod 2) (LinearMap.range convLin) := by
    rw [Matrix.rank, hconj]
    have hr1 : LinearMap.range (T.toLinearMap.comp (convLin.comp T.symm.toLinearMap)) =
        (LinearMap.range (convLin.comp T.symm.toLinearMap)).map T.toLinearMap :=
      LinearMap.range_comp _ _
    have hr2 : LinearMap.range (convLin.comp T.symm.toLinearMap) = LinearMap.range convLin :=
      LinearMap.range_comp_of_range_eq_top _ T.symm.range
    rw [hr1, hr2]
    exact LinearEquiv.finrank_map_eq T (LinearMap.range convLin)
  have hle : LinearMap.range convLin ≤ LinearMap.ker convLin := by
    rintro _ ⟨f, rfl⟩
    rw [LinearMap.mem_ker]
    change A4EA1.conv a (A4EA1.conv a f) = 0
    rw [← A4EA1.conv_assoc, A4EA1.conv_self_eq_zero a heps]
    funext v
    simp [A4EA1.conv]
  have hne : LinearMap.range convLin ≠ LinearMap.ker convLin := by
    intro heq
    apply A4EA1.not_ker_sub_range d hd1 a heps hphi
    intro f hf
    have hmem : f ∈ LinearMap.range convLin := by
      rw [heq, LinearMap.mem_ker]
      exact hf
    exact hmem
  have hlt : LinearMap.range convLin < LinearMap.ker convLin := lt_of_le_of_ne hle hne
  have hfin_lt : Module.finrank (ZMod 2) (LinearMap.range convLin) <
      Module.finrank (ZMod 2) (LinearMap.ker convLin) :=
    Submodule.finrank_lt_finrank_of_lt hlt
  have hsum := LinearMap.finrank_range_add_finrank_ker convLin
  have hdim : Module.finrank (ZMod 2) ((Fin d → ZMod 2) → ZMod 2) = n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, ZMod.card, Fintype.card_fin, hn]
  rw [hdim] at hsum
  change L.rank < n / 2
  rw [hrank_eq]
  have heven : 2 ∣ n := by
    rw [hn]
    exact dvd_pow_self 2 (by omega)
  omega
