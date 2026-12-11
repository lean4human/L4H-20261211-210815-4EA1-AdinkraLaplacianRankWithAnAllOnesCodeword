import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (N n : ℕ) (C : Submodule (ZMod 2) (Fin N → ZMod 2))
    (vertexOrder : ((Fin N → ZMod 2) ⧸ C) ≃ Fin n),
    0 < N →
    (∀ c ∈ C, 4 ∣ (Finset.univ.filter (fun i : Fin N => c i ≠ 0)).card) →
    (fun _ : Fin N => (1 : ZMod 2)) ∈ C →
    let direction (i : Fin N) : (Fin N → ZMod 2) ⧸ C :=
      Submodule.Quotient.mk (fun j : Fin N => if j = i then 1 else 0)
    let laplacian : Matrix (Fin n) (Fin n) (ZMod 2) :=
      Matrix.of fun u v =>
        (if u = v then (N : ZMod 2) else 0) -
          Finset.univ.sum (fun i : Fin N =>
            if v = vertexOrder (vertexOrder.symm u + direction i) then 1 else 0)
    laplacian.rank < n / 2
