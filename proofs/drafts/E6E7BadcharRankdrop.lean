import Mathlib


namespace RankdropRootData

def edge0 (a b : Fin 6) : Bool :=
  decide ((a.val = 0 ∧ (b.val = 1 ∨ b.val = 2 ∨ b.val = 4)) ∨
    (a.val = 2 ∧ b.val = 3) ∨ (4 ≤ a.val ∧ a.val + 1 = b.val))

def step0 (S : Finset (Fin 6 → ℕ)) : Finset (Fin 6 → ℕ) :=
  (S.biUnion fun x => Finset.univ.image fun j => x + Pi.single j 1).filter fun x =>
    (∑ j, x j * x j) = 1 + ∑ j, ∑ l, if edge0 j l then x j * x l else 0

def rows0 : Finset (Fin 6 → ℕ) := (step0^[2]) {0}
def cols0 : Finset (Fin 6 → ℕ) := step0 rows0
def rowList0 : Fin 5 → Fin 6 → ℕ := ![![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 0], ![1, 0, 0, 0, 1, 0], ![1, 0, 1, 0, 0, 0], ![1, 1, 0, 0, 0, 0]]
def colList0 : Fin 5 → Fin 6 → ℕ := ![![1, 0, 0, 0, 1, 1], ![1, 0, 1, 0, 1, 0], ![1, 0, 1, 1, 0, 0], ![1, 1, 0, 0, 1, 0], ![1, 1, 1, 0, 0, 0]]

set_option maxHeartbeats 100000000 in
theorem rows_exact0 : rows0 = Finset.univ.image rowList0 := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem cols_exact0 : cols0 = Finset.univ.image colList0 := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem rows_injective0 : Function.Injective rowList0 := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem cols_injective0 : Function.Injective colList0 := by
  decide +kernel

def edge1 (a b : Fin 7) : Bool :=
  decide ((a.val = 0 ∧ (b.val = 1 ∨ b.val = 2 ∨ b.val = 4)) ∨
    (a.val = 2 ∧ b.val = 3) ∨ (4 ≤ a.val ∧ a.val + 1 = b.val))

def step1 (S : Finset (Fin 7 → ℕ)) : Finset (Fin 7 → ℕ) :=
  (S.biUnion fun x => Finset.univ.image fun j => x + Pi.single j 1).filter fun x =>
    (∑ j, x j * x j) = 1 + ∑ j, ∑ l, if edge1 j l then x j * x l else 0

def rows1 : Finset (Fin 7 → ℕ) := (step1^[3]) {0}
def cols1 : Finset (Fin 7 → ℕ) := step1 rows1
def rowList1 : Fin 6 → Fin 7 → ℕ := ![![0, 0, 0, 0, 1, 1, 1], ![1, 0, 0, 0, 1, 1, 0], ![1, 0, 1, 0, 1, 0, 0], ![1, 0, 1, 1, 0, 0, 0], ![1, 1, 0, 0, 1, 0, 0], ![1, 1, 1, 0, 0, 0, 0]]
def colList1 : Fin 6 → Fin 7 → ℕ := ![![1, 0, 0, 0, 1, 1, 1], ![1, 0, 1, 0, 1, 1, 0], ![1, 0, 1, 1, 1, 0, 0], ![1, 1, 0, 0, 1, 1, 0], ![1, 1, 1, 0, 1, 0, 0], ![1, 1, 1, 1, 0, 0, 0]]

set_option maxHeartbeats 100000000 in
theorem rows_exact1 : rows1 = Finset.univ.image rowList1 := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem cols_exact1 : cols1 = Finset.univ.image colList1 := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem rows_injective1 : Function.Injective rowList1 := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem cols_injective1 : Function.Injective colList1 := by
  decide +kernel

def edge2 (a b : Fin 8) : Bool :=
  decide ((a.val = 0 ∧ (b.val = 1 ∨ b.val = 2 ∨ b.val = 4)) ∨
    (a.val = 2 ∧ b.val = 3) ∨ (4 ≤ a.val ∧ a.val + 1 = b.val))

def step2 (S : Finset (Fin 8 → ℕ)) : Finset (Fin 8 → ℕ) :=
  (S.biUnion fun x => Finset.univ.image fun j => x + Pi.single j 1).filter fun x =>
    (∑ j, x j * x j) = 1 + ∑ j, ∑ l, if edge2 j l then x j * x l else 0

def rows2 : Finset (Fin 8 → ℕ) := (step2^[3]) {0}
def cols2 : Finset (Fin 8 → ℕ) := step2 rows2
def rowList2 : Fin 7 → Fin 8 → ℕ := ![![0, 0, 0, 0, 0, 1, 1, 1], ![0, 0, 0, 0, 1, 1, 1, 0], ![1, 0, 0, 0, 1, 1, 0, 0], ![1, 0, 1, 0, 1, 0, 0, 0], ![1, 0, 1, 1, 0, 0, 0, 0], ![1, 1, 0, 0, 1, 0, 0, 0], ![1, 1, 1, 0, 0, 0, 0, 0]]
def colList2 : Fin 7 → Fin 8 → ℕ := ![![0, 0, 0, 0, 1, 1, 1, 1], ![1, 0, 0, 0, 1, 1, 1, 0], ![1, 0, 1, 0, 1, 1, 0, 0], ![1, 0, 1, 1, 1, 0, 0, 0], ![1, 1, 0, 0, 1, 1, 0, 0], ![1, 1, 1, 0, 1, 0, 0, 0], ![1, 1, 1, 1, 0, 0, 0, 0]]

set_option maxHeartbeats 100000000 in
theorem rows_exact2 : rows2 = Finset.univ.image rowList2 := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem cols_exact2 : cols2 = Finset.univ.image colList2 := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem rows_injective2 : Function.Injective rowList2 := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem cols_injective2 : Function.Injective colList2 := by
  decide +kernel

def edge3 (a b : Fin 8) : Bool :=
  decide ((a.val = 0 ∧ (b.val = 1 ∨ b.val = 2 ∨ b.val = 4)) ∨
    (a.val = 2 ∧ b.val = 3) ∨ (4 ≤ a.val ∧ a.val + 1 = b.val))

def step3 (S : Finset (Fin 8 → ℕ)) : Finset (Fin 8 → ℕ) :=
  (S.biUnion fun x => Finset.univ.image fun j => x + Pi.single j 1).filter fun x =>
    (∑ j, x j * x j) = 1 + ∑ j, ∑ l, if edge3 j l then x j * x l else 0

def rows3 : Finset (Fin 8 → ℕ) := (step3^[9]) {0}
def cols3 : Finset (Fin 8 → ℕ) := step3 rows3
def rowList3 : Fin 6 → Fin 8 → ℕ := ![![2, 1, 1, 0, 2, 1, 1, 1], ![2, 1, 1, 0, 2, 2, 1, 0], ![2, 1, 1, 1, 1, 1, 1, 1], ![2, 1, 1, 1, 2, 1, 1, 0], ![2, 1, 2, 1, 1, 1, 1, 0], ![2, 1, 2, 1, 2, 1, 0, 0]]
def colList3 : Fin 6 → Fin 8 → ℕ := ![![2, 1, 1, 0, 2, 2, 1, 1], ![2, 1, 1, 1, 2, 1, 1, 1], ![2, 1, 1, 1, 2, 2, 1, 0], ![2, 1, 2, 1, 1, 1, 1, 1], ![2, 1, 2, 1, 2, 1, 1, 0], ![3, 1, 2, 1, 2, 1, 0, 0]]

set_option maxHeartbeats 100000000 in
theorem rows_exact3 : rows3 = Finset.univ.image rowList3 := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem cols_exact3 : cols3 = Finset.univ.image colList3 := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem rows_injective3 : Function.Injective rowList3 := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem cols_injective3 : Function.Injective colList3 := by
  decide +kernel

end RankdropRootData


namespace RankdropFiniteCertificates

def matrix0 : Matrix (Fin 5) (Fin 5) ℤ := ![![1, 0, 0, 0, 0], ![0, 0, 1, 0, 0], ![-1, -1, 0, -1, 0], ![0, -1, -1, 0, -1], ![0, 0, 0, -1, -1]]
def vector0 : Fin 5 → ZMod 2 := ![0, 1, 0, 1, 1]

set_option maxHeartbeats 100000000 in
theorem det0 : (matrix0.map (Int.castRingHom ℚ)).det = (-2 : ℚ) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem vector_ne0 : vector0 ≠ 0 := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem kernel0 : ∀ z : Fin 5 → ZMod 2,
    (matrix0.map (Int.castRingHom (ZMod 2))).mulVec z = 0 ↔
      ∃ a : ZMod 2, z = a • vector0 := by
  decide +kernel

def matrix1 : Matrix (Fin 6) (Fin 6) ℤ := ![![1, 0, 0, 0, 0, 0], ![-1, -1, 0, -1, 0, 0], ![0, -1, -1, 0, -1, 0], ![0, 0, -1, 0, 0, -1], ![0, 0, 0, -1, -1, 0], ![0, 0, 0, 0, -1, -1]]
def vector1 : Fin 6 → ZMod 3 := ![0, 1, 1, -1, 1, -1]

set_option maxHeartbeats 100000000 in
theorem det1 : (matrix1.map (Int.castRingHom ℚ)).det = (-3 : ℚ) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem vector_ne1 : vector1 ≠ 0 := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem kernel1 : ∀ z : Fin 6 → ZMod 3,
    (matrix1.map (Int.castRingHom (ZMod 3))).mulVec z = 0 ↔
      ∃ a : ZMod 3, z = a • vector1 := by
  decide +kernel

def matrix2 : Matrix (Fin 7) (Fin 7) ℤ := ![![1, 0, 0, 0, 0, 0, 0], ![-1, 1, 0, 0, 0, 0, 0], ![0, -1, -1, 0, -1, 0, 0], ![0, 0, -1, -1, 0, -1, 0], ![0, 0, 0, -1, 0, 0, -1], ![0, 0, 0, 0, -1, -1, 0], ![0, 0, 0, 0, 0, -1, -1]]
def vector2 : Fin 7 → ZMod 3 := ![0, 0, 1, 1, -1, 1, -1]

set_option maxHeartbeats 100000000 in
theorem det2 : (matrix2.map (Int.castRingHom ℚ)).det = (-3 : ℚ) := by
  norm_num [matrix2, Matrix.map, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply, Matrix.map_apply, Matrix.of_apply, Fin.succAbove]

set_option maxHeartbeats 100000000 in
theorem vector_ne2 : vector2 ≠ 0 := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem kernel2 : ∀ z : Fin 7 → ZMod 3,
    (matrix2.map (Int.castRingHom (ZMod 3))).mulVec z = 0 ↔
      ∃ a : ZMod 3, z = a • vector2 := by
  decide +kernel

def matrix3 : Matrix (Fin 6) (Fin 6) ℤ := ![![-1, -1, 0, 0, 0, 0], ![-1, 0, -1, 0, 0, 0], ![0, -1, 0, -1, 0, 0], ![0, -1, -1, 0, -1, 0], ![0, 0, 0, -1, -1, 0], ![0, 0, 0, 0, -1, 1]]
def vector3 : Fin 6 → ZMod 3 := ![1, -1, -1, 1, -1, -1]

set_option maxHeartbeats 100000000 in
theorem det3 : (matrix3.map (Int.castRingHom ℚ)).det = (-3 : ℚ) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem vector_ne3 : vector3 ≠ 0 := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem kernel3 : ∀ z : Fin 6 → ZMod 3,
    (matrix3.map (Int.castRingHom (ZMod 3))).mulVec z = 0 ↔
      ∃ a : ZMod 3, z = a • vector3 := by
  decide +kernel

end RankdropFiniteCertificates


namespace RankdropWork

theorem rank_of_kernel_line
    (K : Type) [Field K] (m n : Type) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (B : Matrix m n K) (v : n → K) (hv : v ≠ 0)
    (hk : ∀ z, B.mulVec z = 0 ↔ ∃ a : K, z = a • v) :
    B.rank + 1 = Fintype.card n := by
  have hspan : B.mulVecLin.ker = K ∙ v := by
    ext z
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro hz
      obtain ⟨a, ha⟩ := (hk z).mp hz
      exact ⟨a, ha.symm⟩
    · rintro ⟨a, ha⟩
      exact (hk z).mpr ⟨a, ha.symm⟩
  have hdim : Module.finrank K B.mulVecLin.ker = 1 := by
    rw [hspan, finrank_span_singleton hv]
  have h := B.mulVecLin.finrank_range_add_finrank_ker
  rw [hdim, Module.finrank_fintype_fun_eq_card] at h
  exact h

theorem rank_of_square_reindex
    (K : Type) [Field K] (m n : Type) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m n K) (e : m ≃ n)
    (hdet : (A.submatrix id e).det ≠ 0) : A.rank = Fintype.card m := by
  have h := Matrix.rank_of_det_ne_zero hdet
  change (A.submatrix (Equiv.refl m) e).rank = Fintype.card m at h
  rw [Matrix.rank_submatrix A (Equiv.refl m) e] at h
  exact h

theorem kernel_line_of_rank
    (K : Type) [Field K] (m n : Type) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (B : Matrix m n K) (v : n → K) (hv : v ≠ 0)
    (hker : B.mulVec v = 0) (hr : B.rank + 1 = Fintype.card n) :
    ∀ z, B.mulVec z = 0 ↔ ∃ a : K, z = a • v := by
  have hdim : Module.finrank K B.mulVecLin.ker = 1 := by
    have h := B.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card] at h
    change B.rank + Module.finrank K B.mulVecLin.ker = Fintype.card n at h
    omega
  have hle : K ∙ v ≤ B.mulVecLin.ker := by
    apply Submodule.span_le.mpr
    intro z hz
    simp only [Set.mem_singleton_iff] at hz
    subst z
    change B.mulVec v = 0
    exact hker
  have hsp : K ∙ v = B.mulVecLin.ker := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [finrank_span_singleton hv, hdim]
  intro z
  change z ∈ B.mulVecLin.ker ↔ ∃ a : K, z = a • v
  rw [← hsp, Submodule.mem_span_singleton]
  constructor <;> rintro ⟨a, ha⟩ <;> exact ⟨a, ha.symm⟩

theorem transport_kernel_certificate
    (K : Type) [Field K] (m n : Type) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (k : ℕ)
    (B : Matrix m n K) (er : Fin k ≃ m) (ec : Fin k ≃ n)
    (C : Matrix (Fin k) (Fin k) K) (w : Fin k → K) (v : n → K)
    (hC : B.submatrix er ec = C) (hw : w ≠ 0)
    (hkw : ∀ z, C.mulVec z = 0 ↔ ∃ a : K, z = a • w)
    (hv : v ≠ 0) (hkv : B.mulVec v = 0) :
    B.rank = k - 1 ∧ ∀ z, B.mulVec z = 0 ↔ ∃ a : K, z = a • v := by
  have hsmall : C.rank + 1 = k := by
    simpa using rank_of_kernel_line K (Fin k) (Fin k) C w hw hkw
  have hlarge : B.rank + 1 = k := by
    rw [← hC, Matrix.rank_submatrix B er ec] at hsmall
    exact hsmall
  have hn : Fintype.card n = k := by
    simpa using (Fintype.card_congr ec).symm
  constructor
  · omega
  · apply kernel_line_of_rank K m n B v hv hkv
    simpa [hn] using hlarge

theorem transport_full_rank
    (K : Type) [Field K] (m n : Type) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (k : ℕ)
    (B : Matrix m n K) (er : Fin k ≃ m) (ec : Fin k ≃ n)
    (C : Matrix (Fin k) (Fin k) K)
    (hC : B.submatrix er ec = C) (hdet : C.det ≠ 0) : B.rank = k := by
  have hsmall : C.rank = k := by
    simpa using Matrix.rank_of_det_ne_zero hdet
  rw [← hC, Matrix.rank_submatrix B er ec] at hsmall
  exact hsmall

end RankdropWork

namespace RankdropGlue
open RankdropRootData RankdropFiniteCertificates RankdropWork

noncomputable def enumEquiv {α : Type} [DecidableEq α] {k : ℕ}
    (s : Finset α) (f : Fin k → α) (hs : s = Finset.univ.image f)
    (hf : Function.Injective f) : Fin k ≃ ↥s := by
  classical
  let f' : Fin k → ↥s := fun i => ⟨f i, by rw [hs]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  refine Equiv.ofBijective f' ?_
  constructor
  · intro i j hij
    exact hf (congrArg Subtype.val hij)
  · rintro ⟨x, hx⟩
    rw [hs] at hx
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
    exact ⟨i, Subtype.ext hi⟩

def cartan0 : Matrix (Fin 6) (Fin 6) (ZMod 2) := Matrix.of fun a b =>
  if a = b then 2 else if edge0 a b || edge0 b a then -1 else 0

def matrixOrig0 : Matrix (↥rows0) (↥cols0) ℤ := Matrix.of fun y x =>
  if ∀ j, y.val j ≤ x.val j then
    (-1) ^ ((∑ j, x.val j * y.val j) + ∑ j, ∑ l, if edge0 j l then x.val j * y.val l else 0)
  else 0

def code0 (x : Fin 6 → ℕ) : ℕ := ∑ j, x j * 10 ^ (6 - 1 - j.val)

def vectorOrig0 (x : ↥cols0) : ZMod 2 :=
  if code0 x.val ∈ ([101010, 110010, 111000] : List ℕ) then 1
  else if code0 x.val ∈ ([] : List ℕ) then -1 else 0

def cartan1 : Matrix (Fin 7) (Fin 7) (ZMod 3) := Matrix.of fun a b =>
  if a = b then 2 else if edge1 a b || edge1 b a then -1 else 0

def matrixOrig1 : Matrix (↥rows1) (↥cols1) ℤ := Matrix.of fun y x =>
  if ∀ j, y.val j ≤ x.val j then
    (-1) ^ ((∑ j, x.val j * y.val j) + ∑ j, ∑ l, if edge1 j l then x.val j * y.val l else 0)
  else 0

def code1 (x : Fin 7 → ℕ) : ℕ := ∑ j, x j * 10 ^ (7 - 1 - j.val)

def vectorOrig1 (x : ↥cols1) : ZMod 3 :=
  if code1 x.val ∈ ([1010110, 1011100, 1110100] : List ℕ) then 1
  else if code1 x.val ∈ ([1100110, 1111000] : List ℕ) then -1 else 0

def cartan2 : Matrix (Fin 8) (Fin 8) (ZMod 3) := Matrix.of fun a b =>
  if a = b then 2 else if edge2 a b || edge2 b a then -1 else 0

def matrixOrig2 : Matrix (↥rows2) (↥cols2) ℤ := Matrix.of fun y x =>
  if ∀ j, y.val j ≤ x.val j then
    (-1) ^ ((∑ j, x.val j * y.val j) + ∑ j, ∑ l, if edge2 j l then x.val j * y.val l else 0)
  else 0

def code2 (x : Fin 8 → ℕ) : ℕ := ∑ j, x j * 10 ^ (8 - 1 - j.val)

def vectorOrig2 (x : ↥cols2) : ZMod 3 :=
  if code2 x.val ∈ ([10101100, 10111000, 11101000] : List ℕ) then 1
  else if code2 x.val ∈ ([11001100, 11110000] : List ℕ) then -1 else 0

def cartan3 : Matrix (Fin 8) (Fin 8) (ZMod 3) := Matrix.of fun a b =>
  if a = b then 2 else if edge3 a b || edge3 b a then -1 else 0

def matrixOrig3 : Matrix (↥rows3) (↥cols3) ℤ := Matrix.of fun y x =>
  if ∀ j, y.val j ≤ x.val j then
    (-1) ^ ((∑ j, x.val j * y.val j) + ∑ j, ∑ l, if edge3 j l then x.val j * y.val l else 0)
  else 0

def code3 (x : Fin 8 → ℕ) : ℕ := ∑ j, x j * 10 ^ (8 - 1 - j.val)

def vectorOrig3 (x : ↥cols3) : ZMod 3 :=
  if code3 x.val ∈ ([21102211, 21211111] : List ℕ) then 1
  else if code3 x.val ∈ ([21112111, 21112210, 21212110, 31212100] : List ℕ) then -1 else 0

set_option maxHeartbeats 100000000 in
theorem vectorOrigNe0 : vectorOrig0 ≠ 0 := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem vectorOrigKer0 : (matrixOrig0.map (Int.castRingHom (ZMod 2))).mulVec vectorOrig0 = 0 := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem cartanNe0 : cartan0.det ≠ 0 := by
  norm_num [cartan0, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply, Matrix.map_apply, Matrix.of_apply, Fin.succAbove, RankdropRootData.edge0] <;> decide

set_option maxHeartbeats 100000000 in
theorem vectorOrigNe1 : vectorOrig1 ≠ 0 := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem vectorOrigKer1 : (matrixOrig1.map (Int.castRingHom (ZMod 3))).mulVec vectorOrig1 = 0 := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem cartanNe1 : cartan1.det ≠ 0 := by
  norm_num [cartan1, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply, Matrix.map_apply, Matrix.of_apply, Fin.succAbove, RankdropRootData.edge1] <;> decide

set_option maxHeartbeats 100000000 in
theorem vectorOrigNe2 : vectorOrig2 ≠ 0 := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem vectorOrigKer2 : (matrixOrig2.map (Int.castRingHom (ZMod 3))).mulVec vectorOrig2 = 0 := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem cartanNe2 : cartan2.det ≠ 0 := by
  norm_num [cartan2, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply, Matrix.map_apply, Matrix.of_apply, Fin.succAbove, RankdropRootData.edge2] <;> decide

set_option maxHeartbeats 100000000 in
theorem vectorOrigNe3 : vectorOrig3 ≠ 0 := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem vectorOrigKer3 : (matrixOrig3.map (Int.castRingHom (ZMod 3))).mulVec vectorOrig3 = 0 := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem cartanNe3 : cartan3.det ≠ 0 := by
  norm_num [cartan3, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply, Matrix.map_apply, Matrix.of_apply, Fin.succAbove, RankdropRootData.edge3] <;> decide

end RankdropGlue

set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem Conjectures.Liuxiv.E6E7BadcharRankdrop : (∀ (n h p k : ℕ) [Fact p.Prime],
  (n, h, p, k) ∈ ([(6, 3, 2, 5), (7, 4, 3, 6), (8, 4, 3, 7), (8, 10, 3, 6)] :
    List (ℕ × ℕ × ℕ × ℕ)) →
  let I := Fin n
  let edge := fun i j : I =>
    decide ((i.val = 0 ∧ (j.val = 1 ∨ j.val = 2 ∨ j.val = 4)) ∨
      (i.val = 2 ∧ j.val = 3) ∨ (4 ≤ i.val ∧ i.val + 1 = j.val))
  let cartan : Matrix I I (ZMod p) := Matrix.of fun i j =>
    if i = j then 2 else if edge i j || edge j i then -1 else 0
  let root := I → ℕ
  let diag := fun x y : root => ∑ i, x i * y i
  let cross := fun x y : root => ∑ i, ∑ j, if edge i j then x i * y j else 0
  let step := fun S : Finset root => (S.biUnion fun x =>
    Finset.univ.image fun i : I => x + Pi.single i 1).filter fun x =>
      diag x x = 1 + cross x x
  let rows := (step^[h - 1]) {0}
  let cols := step rows
  let M : Matrix (↥rows) (↥cols) ℤ := Matrix.of fun y x =>
    if ∀ i, y.val i ≤ x.val i then (-1) ^ (diag x.val y.val + cross x.val y.val) else 0
  let code := fun x : root => ∑ i, x i * 10 ^ (n - 1 - i.val)
  let pos : List ℕ :=
    if n = 6 then [101010, 110010, 111000]
    else if n = 7 then [1010110, 1011100, 1110100]
    else if h = 4 then [10101100, 10111000, 11101000]
    else [21102211, 21211111]
  let neg : List ℕ :=
    if n = 6 then [] else if n = 7 then [1100110, 1111000]
    else if h = 4 then [11001100, 11110000]
    else [21112111, 21112210, 21212110, 31212100]
  let v := fun x : ↥cols =>
    if code x.val ∈ pos then (1 : ZMod p) else if code x.val ∈ neg then -1 else 0
  let B := M.map (Int.castRingHom (ZMod p))
  cartan.det ≠ 0 ∧ cols.card = k ∧ (M.map (Int.castRingHom ℚ)).rank = k ∧
    B.rank = k - 1 ∧ v ≠ 0 ∧ B.mulVec v = 0 ∧
    ∀ z, B.mulVec z = 0 ↔ ∃ a : ZMod p, z = a • v) := by
  classical
  intro n h p k hp hcase
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Prod.mk.injEq] at hcase
  rcases hcase with hcase | hcase | hcase | hcase
  · rcases hcase with ⟨rfl, rfl, rfl, rfl⟩
    change RankdropGlue.cartan0.det ≠ 0 ∧ RankdropRootData.cols0.card = 5 ∧
      (RankdropGlue.matrixOrig0.map (Int.castRingHom ℚ)).rank = 5 ∧
      (RankdropGlue.matrixOrig0.map (Int.castRingHom (ZMod 2))).rank = 4 ∧
      RankdropGlue.vectorOrig0 ≠ 0 ∧
      (RankdropGlue.matrixOrig0.map (Int.castRingHom (ZMod 2))).mulVec RankdropGlue.vectorOrig0 = 0 ∧
      ∀ z, (RankdropGlue.matrixOrig0.map (Int.castRingHom (ZMod 2))).mulVec z = 0 ↔
        ∃ a : ZMod 2, z = a • RankdropGlue.vectorOrig0
    let er : Fin 5 ≃ ↥RankdropRootData.rows0 :=
      RankdropGlue.enumEquiv RankdropRootData.rows0 RankdropRootData.rowList0
        RankdropRootData.rows_exact0 RankdropRootData.rows_injective0
    let ec : Fin 5 ≃ ↥RankdropRootData.cols0 :=
      RankdropGlue.enumEquiv RankdropRootData.cols0 RankdropRootData.colList0
        RankdropRootData.cols_exact0 RankdropRootData.cols_injective0
    have hm : RankdropGlue.matrixOrig0.submatrix er ec = RankdropFiniteCertificates.matrix0 := by
      decide +kernel
    have hq : (RankdropGlue.matrixOrig0.map (Int.castRingHom ℚ)).submatrix er ec =
        RankdropFiniteCertificates.matrix0.map (Int.castRingHom ℚ) := by
      ext a b
      simpa [Matrix.submatrix, Matrix.map] using
        congrArg (fun M : Matrix (Fin 5) (Fin 5) ℤ => (M a b : ℚ)) hm
    have hz : (RankdropGlue.matrixOrig0.map (Int.castRingHom (ZMod 2))).submatrix er ec =
        RankdropFiniteCertificates.matrix0.map (Int.castRingHom (ZMod 2)) := by
      ext a b
      simpa [Matrix.submatrix, Matrix.map] using
        congrArg (fun M : Matrix (Fin 5) (Fin 5) ℤ => (M a b : ZMod 2)) hm
    have hv : RankdropGlue.vectorOrig0 ≠ 0 := RankdropGlue.vectorOrigNe0
    have hvk : (RankdropGlue.matrixOrig0.map (Int.castRingHom (ZMod 2))).mulVec RankdropGlue.vectorOrig0 = 0 := RankdropGlue.vectorOrigKer0
    have hfull : (RankdropGlue.matrixOrig0.map (Int.castRingHom ℚ)).rank = 5 := by
      apply RankdropWork.transport_full_rank ℚ _ _ 5 _ er ec
        (RankdropFiniteCertificates.matrix0.map (Int.castRingHom ℚ)) hq
      rw [RankdropFiniteCertificates.det0]
      norm_num
    have hmod := RankdropWork.transport_kernel_certificate (ZMod 2) _ _ 5
      (RankdropGlue.matrixOrig0.map (Int.castRingHom (ZMod 2))) er ec
      (RankdropFiniteCertificates.matrix0.map (Int.castRingHom (ZMod 2)))
      RankdropFiniteCertificates.vector0 RankdropGlue.vectorOrig0 hz
      RankdropFiniteCertificates.vector_ne0 RankdropFiniteCertificates.kernel0 hv hvk
    refine ⟨?_, ?_, hfull, hmod.1, hv, hvk, hmod.2⟩
    · exact RankdropGlue.cartanNe0
    · decide +kernel
  · rcases hcase with ⟨rfl, rfl, rfl, rfl⟩
    change RankdropGlue.cartan1.det ≠ 0 ∧ RankdropRootData.cols1.card = 6 ∧
      (RankdropGlue.matrixOrig1.map (Int.castRingHom ℚ)).rank = 6 ∧
      (RankdropGlue.matrixOrig1.map (Int.castRingHom (ZMod 3))).rank = 5 ∧
      RankdropGlue.vectorOrig1 ≠ 0 ∧
      (RankdropGlue.matrixOrig1.map (Int.castRingHom (ZMod 3))).mulVec RankdropGlue.vectorOrig1 = 0 ∧
      ∀ z, (RankdropGlue.matrixOrig1.map (Int.castRingHom (ZMod 3))).mulVec z = 0 ↔
        ∃ a : ZMod 3, z = a • RankdropGlue.vectorOrig1
    let er : Fin 6 ≃ ↥RankdropRootData.rows1 :=
      RankdropGlue.enumEquiv RankdropRootData.rows1 RankdropRootData.rowList1
        RankdropRootData.rows_exact1 RankdropRootData.rows_injective1
    let ec : Fin 6 ≃ ↥RankdropRootData.cols1 :=
      RankdropGlue.enumEquiv RankdropRootData.cols1 RankdropRootData.colList1
        RankdropRootData.cols_exact1 RankdropRootData.cols_injective1
    have hm : RankdropGlue.matrixOrig1.submatrix er ec = RankdropFiniteCertificates.matrix1 := by
      decide +kernel
    have hq : (RankdropGlue.matrixOrig1.map (Int.castRingHom ℚ)).submatrix er ec =
        RankdropFiniteCertificates.matrix1.map (Int.castRingHom ℚ) := by
      ext a b
      simpa [Matrix.submatrix, Matrix.map] using
        congrArg (fun M : Matrix (Fin 6) (Fin 6) ℤ => (M a b : ℚ)) hm
    have hz : (RankdropGlue.matrixOrig1.map (Int.castRingHom (ZMod 3))).submatrix er ec =
        RankdropFiniteCertificates.matrix1.map (Int.castRingHom (ZMod 3)) := by
      ext a b
      simpa [Matrix.submatrix, Matrix.map] using
        congrArg (fun M : Matrix (Fin 6) (Fin 6) ℤ => (M a b : ZMod 3)) hm
    have hv : RankdropGlue.vectorOrig1 ≠ 0 := RankdropGlue.vectorOrigNe1
    have hvk : (RankdropGlue.matrixOrig1.map (Int.castRingHom (ZMod 3))).mulVec RankdropGlue.vectorOrig1 = 0 := RankdropGlue.vectorOrigKer1
    have hfull : (RankdropGlue.matrixOrig1.map (Int.castRingHom ℚ)).rank = 6 := by
      apply RankdropWork.transport_full_rank ℚ _ _ 6 _ er ec
        (RankdropFiniteCertificates.matrix1.map (Int.castRingHom ℚ)) hq
      rw [RankdropFiniteCertificates.det1]
      norm_num
    have hmod := RankdropWork.transport_kernel_certificate (ZMod 3) _ _ 6
      (RankdropGlue.matrixOrig1.map (Int.castRingHom (ZMod 3))) er ec
      (RankdropFiniteCertificates.matrix1.map (Int.castRingHom (ZMod 3)))
      RankdropFiniteCertificates.vector1 RankdropGlue.vectorOrig1 hz
      RankdropFiniteCertificates.vector_ne1 RankdropFiniteCertificates.kernel1 hv hvk
    refine ⟨?_, ?_, hfull, hmod.1, hv, hvk, hmod.2⟩
    · exact RankdropGlue.cartanNe1
    · decide +kernel
  · rcases hcase with ⟨rfl, rfl, rfl, rfl⟩
    change RankdropGlue.cartan2.det ≠ 0 ∧ RankdropRootData.cols2.card = 7 ∧
      (RankdropGlue.matrixOrig2.map (Int.castRingHom ℚ)).rank = 7 ∧
      (RankdropGlue.matrixOrig2.map (Int.castRingHom (ZMod 3))).rank = 6 ∧
      RankdropGlue.vectorOrig2 ≠ 0 ∧
      (RankdropGlue.matrixOrig2.map (Int.castRingHom (ZMod 3))).mulVec RankdropGlue.vectorOrig2 = 0 ∧
      ∀ z, (RankdropGlue.matrixOrig2.map (Int.castRingHom (ZMod 3))).mulVec z = 0 ↔
        ∃ a : ZMod 3, z = a • RankdropGlue.vectorOrig2
    let er : Fin 7 ≃ ↥RankdropRootData.rows2 :=
      RankdropGlue.enumEquiv RankdropRootData.rows2 RankdropRootData.rowList2
        RankdropRootData.rows_exact2 RankdropRootData.rows_injective2
    let ec : Fin 7 ≃ ↥RankdropRootData.cols2 :=
      RankdropGlue.enumEquiv RankdropRootData.cols2 RankdropRootData.colList2
        RankdropRootData.cols_exact2 RankdropRootData.cols_injective2
    have hm : RankdropGlue.matrixOrig2.submatrix er ec = RankdropFiniteCertificates.matrix2 := by
      decide +kernel
    have hq : (RankdropGlue.matrixOrig2.map (Int.castRingHom ℚ)).submatrix er ec =
        RankdropFiniteCertificates.matrix2.map (Int.castRingHom ℚ) := by
      ext a b
      simpa [Matrix.submatrix, Matrix.map] using
        congrArg (fun M : Matrix (Fin 7) (Fin 7) ℤ => (M a b : ℚ)) hm
    have hz : (RankdropGlue.matrixOrig2.map (Int.castRingHom (ZMod 3))).submatrix er ec =
        RankdropFiniteCertificates.matrix2.map (Int.castRingHom (ZMod 3)) := by
      ext a b
      simpa [Matrix.submatrix, Matrix.map] using
        congrArg (fun M : Matrix (Fin 7) (Fin 7) ℤ => (M a b : ZMod 3)) hm
    have hv : RankdropGlue.vectorOrig2 ≠ 0 := RankdropGlue.vectorOrigNe2
    have hvk : (RankdropGlue.matrixOrig2.map (Int.castRingHom (ZMod 3))).mulVec RankdropGlue.vectorOrig2 = 0 := RankdropGlue.vectorOrigKer2
    have hfull : (RankdropGlue.matrixOrig2.map (Int.castRingHom ℚ)).rank = 7 := by
      apply RankdropWork.transport_full_rank ℚ _ _ 7 _ er ec
        (RankdropFiniteCertificates.matrix2.map (Int.castRingHom ℚ)) hq
      rw [RankdropFiniteCertificates.det2]
      norm_num
    have hmod := RankdropWork.transport_kernel_certificate (ZMod 3) _ _ 7
      (RankdropGlue.matrixOrig2.map (Int.castRingHom (ZMod 3))) er ec
      (RankdropFiniteCertificates.matrix2.map (Int.castRingHom (ZMod 3)))
      RankdropFiniteCertificates.vector2 RankdropGlue.vectorOrig2 hz
      RankdropFiniteCertificates.vector_ne2 RankdropFiniteCertificates.kernel2 hv hvk
    refine ⟨?_, ?_, hfull, hmod.1, hv, hvk, hmod.2⟩
    · exact RankdropGlue.cartanNe2
    · decide +kernel
  · rcases hcase with ⟨rfl, rfl, rfl, rfl⟩
    change RankdropGlue.cartan3.det ≠ 0 ∧ RankdropRootData.cols3.card = 6 ∧
      (RankdropGlue.matrixOrig3.map (Int.castRingHom ℚ)).rank = 6 ∧
      (RankdropGlue.matrixOrig3.map (Int.castRingHom (ZMod 3))).rank = 5 ∧
      RankdropGlue.vectorOrig3 ≠ 0 ∧
      (RankdropGlue.matrixOrig3.map (Int.castRingHom (ZMod 3))).mulVec RankdropGlue.vectorOrig3 = 0 ∧
      ∀ z, (RankdropGlue.matrixOrig3.map (Int.castRingHom (ZMod 3))).mulVec z = 0 ↔
        ∃ a : ZMod 3, z = a • RankdropGlue.vectorOrig3
    let er : Fin 6 ≃ ↥RankdropRootData.rows3 :=
      RankdropGlue.enumEquiv RankdropRootData.rows3 RankdropRootData.rowList3
        RankdropRootData.rows_exact3 RankdropRootData.rows_injective3
    let ec : Fin 6 ≃ ↥RankdropRootData.cols3 :=
      RankdropGlue.enumEquiv RankdropRootData.cols3 RankdropRootData.colList3
        RankdropRootData.cols_exact3 RankdropRootData.cols_injective3
    have hm : RankdropGlue.matrixOrig3.submatrix er ec = RankdropFiniteCertificates.matrix3 := by
      decide +kernel
    have hq : (RankdropGlue.matrixOrig3.map (Int.castRingHom ℚ)).submatrix er ec =
        RankdropFiniteCertificates.matrix3.map (Int.castRingHom ℚ) := by
      ext a b
      simpa [Matrix.submatrix, Matrix.map] using
        congrArg (fun M : Matrix (Fin 6) (Fin 6) ℤ => (M a b : ℚ)) hm
    have hz : (RankdropGlue.matrixOrig3.map (Int.castRingHom (ZMod 3))).submatrix er ec =
        RankdropFiniteCertificates.matrix3.map (Int.castRingHom (ZMod 3)) := by
      ext a b
      simpa [Matrix.submatrix, Matrix.map] using
        congrArg (fun M : Matrix (Fin 6) (Fin 6) ℤ => (M a b : ZMod 3)) hm
    have hv : RankdropGlue.vectorOrig3 ≠ 0 := RankdropGlue.vectorOrigNe3
    have hvk : (RankdropGlue.matrixOrig3.map (Int.castRingHom (ZMod 3))).mulVec RankdropGlue.vectorOrig3 = 0 := RankdropGlue.vectorOrigKer3
    have hfull : (RankdropGlue.matrixOrig3.map (Int.castRingHom ℚ)).rank = 6 := by
      apply RankdropWork.transport_full_rank ℚ _ _ 6 _ er ec
        (RankdropFiniteCertificates.matrix3.map (Int.castRingHom ℚ)) hq
      rw [RankdropFiniteCertificates.det3]
      norm_num
    have hmod := RankdropWork.transport_kernel_certificate (ZMod 3) _ _ 6
      (RankdropGlue.matrixOrig3.map (Int.castRingHom (ZMod 3))) er ec
      (RankdropFiniteCertificates.matrix3.map (Int.castRingHom (ZMod 3)))
      RankdropFiniteCertificates.vector3 RankdropGlue.vectorOrig3 hz
      RankdropFiniteCertificates.vector_ne3 RankdropFiniteCertificates.kernel3 hv hvk
    refine ⟨?_, ?_, hfull, hmod.1, hv, hvk, hmod.2⟩
    · exact RankdropGlue.cartanNe3
    · decide +kernel
