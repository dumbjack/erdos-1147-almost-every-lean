module

public import Mathlib

@[expose] public section

open Filter MeasureTheory
open scoped Pointwise Topology

noncomputable def distToNearestInt (x : ℝ) : ℝ := |x - round x|

namespace Set

variable {M : Type*} [CommMonoid M] {A : Set M} {m n : ℕ}

@[to_additive]
def IsAsymptoticMulBasisOfOrder (A : Set M) (n : ℕ) : Prop :=
  ∀ᶠ a in cofinite, a ∈ A ^ n

end Set

namespace Erdos1147

def recurrenceSet (α : ℝ) (ε : ℕ → ℝ) : Set ℕ :=
  {n | 1 ≤ n ∧ distToNearestInt (α * n ^ 2) < ε n}

section Helpers

/-! ### Part 1: Elementary properties of `distToNearestInt` -/

private lemma distToNearestInt_le_abs_sub_int (x : ℝ) (k : ℤ) :
    distToNearestInt x ≤ |x - (k : ℝ)| := by
  unfold distToNearestInt
  by_cases hk : k = round x
  · rw [hk]
  · have hdiff : (1 : ℝ) ≤ |(k : ℝ) - (round x : ℝ)| := by
      have hne : k - round x ≠ 0 := sub_ne_zero.mpr hk
      have h1 : (1 : ℤ) ≤ |k - round x| := Int.one_le_abs hne
      have h2 : ((1 : ℤ) : ℝ) ≤ ((|k - round x| : ℤ) : ℝ) := Int.cast_le.mpr h1
      simpa [Int.cast_abs, Int.cast_sub] using h2
    have hround : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
    have htri : |(k : ℝ) - (round x : ℝ)| ≤ |x - (k : ℝ)| + |x - (round x : ℝ)| := by
      calc |(k : ℝ) - (round x : ℝ)|
          = |(x - (round x : ℝ)) - (x - (k : ℝ))| := by ring_nf
        _ ≤ |x - (round x : ℝ)| + |x - (k : ℝ)| := abs_sub _ _
        _ = |x - (k : ℝ)| + |x - (round x : ℝ)| := add_comm _ _
    linarith

private lemma distToNearestInt_sub_le (x y : ℝ) :
    distToNearestInt (x - y) ≤ distToNearestInt x + distToNearestInt y := by
  calc distToNearestInt (x - y)
      ≤ |(x - y) - ((round x - round y : ℤ) : ℝ)| :=
        distToNearestInt_le_abs_sub_int (x - y) (round x - round y)
    _ = |(x - (round x : ℝ)) - (y - (round y : ℝ))| := by push_cast; ring_nf
    _ ≤ |x - (round x : ℝ)| + |y - (round y : ℝ)| := abs_sub _ _

private lemma distToNearestInt_half_add_int_ge (k : ℤ) (r : ℝ) :
    1 / 2 - |r| ≤ distToNearestInt ((k : ℝ) + 1 / 2 + r) := by
  unfold distToNearestInt
  set n : ℤ := round ((k : ℝ) + 1 / 2 + r)
  have hhalf : (1 / 2 : ℝ) ≤ |(k : ℝ) - (n : ℝ) + 1 / 2| := by
    rcases le_or_gt n k with hle | hlt
    · have hle' : (n : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hle
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hge : k + 1 ≤ n := hlt
      have hge' : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hge
      rw [abs_of_nonpos (by linarith)]
      linarith
  have htri : |(k : ℝ) - (n : ℝ) + 1 / 2| ≤
      |((k : ℝ) + 1 / 2 + r) - (n : ℝ)| + |r| := by
    calc |(k : ℝ) - (n : ℝ) + 1 / 2|
        = |(((k : ℝ) + 1 / 2 + r) - (n : ℝ)) - r| := by ring_nf
      _ ≤ |((k : ℝ) + 1 / 2 + r) - (n : ℝ)| + |r| := abs_sub _ _
  linarith

private lemma distToNearestInt_lt_half_of_not_int_two_mul (x : ℝ)
    (hx : ∀ k : ℤ, (2 : ℝ) * x ≠ (k : ℝ)) : distToNearestInt x < 1 / 2 := by
  unfold distToNearestInt
  have hle : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
  refine lt_of_le_of_ne hle ?_
  intro heq
  rcases eq_or_eq_neg_of_abs_eq heq with hpos | hneg
  · exfalso
    apply hx (2 * round x + 1)
    push_cast
    linarith
  · exfalso
    apply hx (2 * round x - 1)
    push_cast
    linarith

/-! ### Part 2: Elementary counting & disjoint intervals for Lebesgue density -/

private noncomputable def approxInterval (δ : ℝ) (m : ℕ) (p : ℤ) : Set ℝ :=
  Set.Ioo ((p : ℝ) / (2 * (m : ℝ)) - δ / (4 * (m : ℝ) ^ 2))
          ((p : ℝ) / (2 * (m : ℝ)) + δ / (4 * (m : ℝ) ^ 2))

private noncomputable def goodApproxSet (δ : ℝ) (M₀ : ℕ) : Set ℝ :=
  ⋃ (m : ℕ) (_ : M₀ ≤ m) (_ : Odd m) (p : ℤ) (_ : Odd p), approxInterval δ m p

private lemma isOpen_goodApproxSet (δ : ℝ) (M₀ : ℕ) : IsOpen (goodApproxSet δ M₀) := by
  unfold goodApproxSet approxInterval
  repeat' apply isOpen_iUnion; intro _
  exact isOpen_Ioo

private lemma sum_odd_range (n : ℕ) : ∑ j ∈ Finset.range n, (2 * j + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma sum_inv_odd_sq_le (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2) ≤ 1 / 4 := by
  have hterm : ∀ k ∈ Finset.Icc 1 M,
      (1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2) ≤
      (1 / 4 : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hpos1 : (0 : ℝ) < (k : ℝ) := by linarith
    have hpos2 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hpos3 : (0 : ℝ) < (2 * (k : ℝ) + 1) ^ 2 := by positivity
    rw [show (1 / 4 : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) =
        1 / (4 * (k : ℝ) * ((k : ℝ) + 1)) by field_simp; ring]
    rw [one_div_le_one_div hpos3 (by positivity)]
    nlinarith
  have hle : ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2) ≤
      ∑ k ∈ Finset.Icc 1 M, (1 / 4 : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) :=
    Finset.sum_le_sum hterm
  have htelesc : ∀ N : ℕ,
      ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ) - 1 / ((k : ℝ) + 1)) =
      1 - 1 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
      have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih]
      push_cast
      ring
  calc ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2)
      ≤ ∑ k ∈ Finset.Icc 1 M, (1 / 4 : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := hle
    _ = (1 / 4 : ℝ) * ∑ k ∈ Finset.Icc 1 M, ((1 : ℝ) / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
        rw [Finset.mul_sum]
    _ = (1 / 4 : ℝ) * (1 - 1 / ((M : ℝ) + 1)) := by rw [htelesc M]
    _ ≤ 1 / 4 := by
        have : (0 : ℝ) ≤ 1 / ((M : ℝ) + 1) := by positivity
        linarith

private lemma card_odd_Icc_ge (A B : ℤ) :
    ((B : ℝ) - (A : ℝ)) / 2 - 4 ≤
      (((Finset.Icc A B).filter Odd).card : ℝ) := by
  let lo : ℤ := A / 2 + 1
  let hi : ℤ := (B - 1) / 2 - 1
  have hsub : (Finset.Icc lo hi).image (fun k : ℤ => 2 * k + 1) ⊆
      (Finset.Icc A B).filter Odd := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ⟨k, by ring⟩⟩
  have hinj : Set.InjOn (fun k : ℤ => 2 * k + 1) (Finset.Icc lo hi : Set ℤ) := by
    intro x _ y _ hxy; dsimp only at hxy; omega
  have hcard : (Finset.Icc lo hi).card ≤ ((Finset.Icc A B).filter Odd).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  have hcard_real : ((hi : ℝ) - (lo : ℝ)) ≤ ((Finset.Icc lo hi).card : ℝ) := by
    rw [Int.card_Icc]
    by_cases h : hi + 1 - lo ≥ 0
    · have h1 : ((hi + 1 - lo).toNat : ℤ) = hi + 1 - lo := Int.toNat_of_nonneg h
      have h2 : (((hi + 1 - lo).toNat : ℤ) : ℝ) = ((hi + 1 - lo : ℤ) : ℝ) := by exact_mod_cast h1
      push_cast at h2
      linarith
    · have h2 : (hi : ℝ) - (lo : ℝ) < 0 := by
        have : hi - lo < 0 := by omega
        exact_mod_cast this
      have h3 : (0 : ℝ) ≤ ((hi + 1 - lo).toNat : ℝ) := Nat.cast_nonneg _
      linarith
  have hdiv : ((B : ℝ) - (A : ℝ)) / 2 - 4 ≤ (hi : ℝ) - (lo : ℝ) := by
    have h1 : 2 * lo ≤ A + 2 := by omega
    have h2 : B - 4 ≤ 2 * hi := by omega
    have h1' : 2 * (lo : ℝ) ≤ (A : ℝ) + 2 := by exact_mod_cast h1
    have h2' : (B : ℝ) - 4 ≤ 2 * (hi : ℝ) := by exact_mod_cast h2
    linarith
  have hcard' : ((Finset.Icc lo hi).card : ℝ) ≤ (((Finset.Icc A B).filter Odd).card : ℝ) := by
    exact_mod_cast hcard
  linarith

private lemma card_odd_Icc_le (A B : ℤ) :
    (((Finset.Icc A B).filter Odd).card : ℝ) ≤ max 0 (((B : ℝ) - (A : ℝ)) / 2 + 2) := by
  by_cases hAB : B < A
  · have hemp : Finset.Icc A B = ∅ := Finset.Icc_eq_empty (not_le.mpr hAB)
    simp [hemp]
  · push Not at hAB
    let lo : ℤ := (A - 1) / 2
    let hi : ℤ := B / 2
    have hsub : (Finset.Icc A B).filter Odd ⊆
        (Finset.Icc lo hi).image (fun k : ℤ => 2 * k + 1) := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_Icc] at hp
      rcases hp.2 with ⟨k, rfl⟩
      rw [Finset.mem_image]
      refine ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
    have hcard : ((Finset.Icc A B).filter Odd).card ≤ (Finset.Icc lo hi).card := by
      calc ((Finset.Icc A B).filter Odd).card
          ≤ ((Finset.Icc lo hi).image (fun k : ℤ => 2 * k + 1)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc lo hi).card := Finset.card_image_le
    have hlo_le : lo ≤ hi := by omega
    have hcard_eq : ((Finset.Icc lo hi).card : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by
      rw [Int.card_Icc]
      have hnonneg : 0 ≤ hi + 1 - lo := by omega
      have h1 : ((hi + 1 - lo).toNat : ℤ) = hi + 1 - lo := Int.toNat_of_nonneg hnonneg
      have h2 : (((hi + 1 - lo).toNat : ℤ) : ℝ) = ((hi + 1 - lo : ℤ) : ℝ) := by exact_mod_cast h1
      push_cast at h2
      linarith
    have hdiv : (hi : ℝ) + 1 - (lo : ℝ) ≤ ((B : ℝ) - (A : ℝ)) / 2 + 2 := by
      have h1 : 2 * hi ≤ B := by omega
      have h2 : A - 2 ≤ 2 * lo := by omega
      have h1' : 2 * (hi : ℝ) ≤ (B : ℝ) := by exact_mod_cast h1
      have h2' : (A : ℝ) - 2 ≤ 2 * (lo : ℝ) := by exact_mod_cast h2
      linarith
    have hcard' : (((Finset.Icc A B).filter Odd).card : ℝ) ≤ ((Finset.Icc lo hi).card : ℝ) := by
      exact_mod_cast hcard
    exact le_trans (le_trans hcard' (by linarith)) (le_max_right _ _)

private noncomputable def allOddPairs (M : ℕ) (a b : ℝ) : Finset (ℕ × ℤ) :=
  ((Finset.Icc M (2 * M)).filter Odd).sigma
    (fun m => (Finset.Icc (⌈2 * (m : ℝ) * a⌉ + 1) (⌊2 * (m : ℝ) * b⌋ - 1)).filter Odd)
  |>.map ⟨fun x => (x.1, x.2), fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl⟩

private noncomputable def coprimeOddPairs (M : ℕ) (a b : ℝ) : Finset (ℕ × ℤ) :=
  (allOddPairs M a b).filter (fun x => Nat.Coprime x.2.natAbs x.1)

private lemma mem_allOddPairs {M : ℕ} {a b : ℝ} {x : ℕ × ℤ} :
    x ∈ allOddPairs M a b ↔
      (M ≤ x.1 ∧ x.1 ≤ 2 * M ∧ Odd x.1) ∧
      (⌈2 * (x.1 : ℝ) * a⌉ + 1 ≤ x.2 ∧ x.2 ≤ ⌊2 * (x.1 : ℝ) * b⌋ - 1 ∧ Odd x.2) := by
  unfold allOddPairs
  simp only [Finset.mem_map, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Sigma.exists]
  constructor
  · rintro ⟨m, p, ⟨⟨⟨hm1, hm2⟩, hmo⟩, ⟨⟨hp1, hp2⟩, hpo⟩⟩, h⟩
    cases h
    exact ⟨⟨hm1, hm2, hmo⟩, ⟨hp1, hp2, hpo⟩⟩
  · rintro ⟨⟨hm1, hm2, hmo⟩, ⟨hp1, hp2, hpo⟩⟩
    exact ⟨x.1, x.2, ⟨⟨⟨hm1, hm2⟩, hmo⟩, ⟨⟨hp1, hp2⟩, hpo⟩⟩, rfl⟩

private lemma card_allOddPairs_ge (M : ℕ) (hM : 4 ≤ M) (a b : ℝ) (hab : a < b) :
    (3 / 4 : ℝ) * (M : ℝ) ^ 2 * (b - a) - ((b - a) + 3) * (M : ℝ) - ((b - a) + 12) ≤
      ((allOddPairs M a b).card : ℝ) := by
  set L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hab
  have hcard_eq : (allOddPairs M a b).card =
      ∑ m ∈ (Finset.Icc M (2 * M)).filter Odd,
        ((Finset.Icc (⌈2 * (m : ℝ) * a⌉ + 1) (⌊2 * (m : ℝ) * b⌋ - 1)).filter Odd).card := by
    unfold allOddPairs
    rw [Finset.card_map, Finset.card_sigma]
  rw [hcard_eq, Nat.cast_sum]
  have hinner : ∀ m ∈ (Finset.Icc M (2 * M)).filter Odd,
      (m : ℝ) * L - 6 ≤
      (((Finset.Icc (⌈2 * (m : ℝ) * a⌉ + 1) (⌊2 * (m : ℝ) * b⌋ - 1)).filter Odd).card : ℝ) := by
    intro m _
    have h1 := card_odd_Icc_ge (⌈2 * (m : ℝ) * a⌉ + 1) (⌊2 * (m : ℝ) * b⌋ - 1)
    have hceil : (⌈2 * (m : ℝ) * a⌉ : ℝ) < 2 * (m : ℝ) * a + 1 := Int.ceil_lt_add_one _
    have hfloor : 2 * (m : ℝ) * b - 1 < (⌊2 * (m : ℝ) * b⌋ : ℝ) := Int.sub_one_lt_floor _
    push_cast at h1
    linarith
  have hsum1 : ∑ m ∈ (Finset.Icc M (2 * M)).filter Odd, ((m : ℝ) * L - 6) ≤
      ∑ m ∈ (Finset.Icc M (2 * M)).filter Odd,
        (((Finset.Icc (⌈2 * (m : ℝ) * a⌉ + 1) (⌊2 * (m : ℝ) * b⌋ - 1)).filter Odd).card : ℝ) :=
    Finset.sum_le_sum hinner
  -- Restrict to m = 2*j + 1 for j ∈ Ico (M/2 + 1) M
  let J := Finset.Ico (M / 2 + 1) M
  have hJsub : J.image (fun j => 2 * j + 1) ⊆ (Finset.Icc M (2 * M)).filter Odd := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
    rw [Finset.mem_Ico] at hj
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, ⟨j, by ring⟩⟩
  have hJinj : Set.InjOn (fun j : ℕ => 2 * j + 1) (J : Set ℕ) := by
    intro x _ y _ hxy; dsimp only at hxy; omega
  have hsum_odd_ge : (3 / 4 : ℝ) * (M : ℝ) ^ 2 - (M : ℝ) - 1 ≤
      ∑ m ∈ (Finset.Icc M (2 * M)).filter Odd, (m : ℝ) := by
    have hle1 : ∑ m ∈ J.image (fun j : ℕ => 2 * j + 1), (m : ℝ) ≤
        ∑ m ∈ (Finset.Icc M (2 * M)).filter Odd, (m : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hJsub (fun _ _ _ => Nat.cast_nonneg _)
    rw [Finset.sum_image (fun x hx y hy hxy => hJinj hx hy hxy)] at hle1
    have hnat_sum : ∑ j ∈ J, (2 * j + 1) = M ^ 2 - (M / 2 + 1) ^ 2 := by
      have hle_sub : M / 2 + 1 ≤ M := by omega
      have hunion : Finset.range (M / 2 + 1) ∪ J = Finset.range M := by
        ext x; simp only [Finset.mem_union, Finset.mem_range, J, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (M / 2 + 1)) J := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_range] at hx1
        rw [Finset.mem_Ico] at hx2
        omega
      have hadd := Finset.sum_union hdisj (f := fun j => 2 * j + 1)
      rw [hunion, sum_odd_range, sum_odd_range] at hadd
      omega
    have hcast_sum : ∑ j ∈ J, ((2 * j + 1 : ℕ) : ℝ) =
        ((M : ℝ) ^ 2 - ((M / 2 + 1 : ℕ) : ℝ) ^ 2) := by
      have hle_sq : (M / 2 + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h1 : (∑ j ∈ J, (2 * j + 1) : ℕ) = M ^ 2 - (M / 2 + 1) ^ 2 := hnat_sum
      have h2 : ((∑ j ∈ J, (2 * j + 1) : ℕ) : ℝ) = ((M ^ 2 - (M / 2 + 1) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast h1
      rw [Nat.cast_sum, Nat.cast_sub hle_sq] at h2
      simpa [Nat.cast_pow] using h2
    have hdiv_le : ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) / 2 := by
      have : 2 * (M / 2) ≤ M := Nat.mul_div_le M 2
      have : (2 : ℝ) * ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast this
      linarith
    have hcast_div : ((M / 2 + 1 : ℕ) : ℝ) ≤ (M : ℝ) / 2 + 1 := by
      push_cast; linarith
    have hnonneg : (0 : ℝ) ≤ ((M / 2 + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hsq_le : ((M / 2 + 1 : ℕ) : ℝ) ^ 2 ≤ ((M : ℝ) / 2 + 1) ^ 2 := by nlinarith
    linarith
  -- Also bound the number of odd m in [M, 2*M] by M/2 + 2
  have hcard_m_le : (((Finset.Icc M (2 * M)).filter Odd).card : ℝ) ≤ (M : ℝ) / 2 + 2 := by
    have hsub : (Finset.Icc M (2 * M)).filter Odd ⊆
        (Finset.Icc (M / 2) M).image (fun j => 2 * j + 1) := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      rcases hm.2 with ⟨j, rfl⟩
      rw [Finset.mem_image]
      exact ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
    have hc : ((Finset.Icc M (2 * M)).filter Odd).card ≤ (Finset.Icc (M / 2) M).card :=
      le_trans (Finset.card_le_card hsub) Finset.card_image_le
    rw [Nat.card_Icc] at hc
    have hc' : (((Finset.Icc M (2 * M)).filter Odd).card : ℝ) ≤ ((M + 1 - M / 2 : ℕ) : ℝ) := by
      exact_mod_cast hc
    have hle : M / 2 ≤ M + 1 := by omega
    rw [Nat.cast_sub hle] at hc'
    have hdiv_ge : (M : ℝ) / 2 - 1 / 2 ≤ ((M / 2 : ℕ) : ℝ) := by
      have : M ≤ 2 * (M / 2) + 1 := by omega
      have : (M : ℝ) ≤ 2 * ((M / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    push_cast at hc'
    linarith
  have hsum_expand : ∑ m ∈ (Finset.Icc M (2 * M)).filter Odd, ((m : ℝ) * L - 6) =
      (∑ m ∈ (Finset.Icc M (2 * M)).filter Odd, (m : ℝ)) * L -
      6 * (((Finset.Icc M (2 * M)).filter Odd).card : ℝ) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    ring
  have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  nlinarith

private lemma card_divisible_pairs_le (M d : ℕ) (hd : 1 ≤ d) (a b : ℝ) (hab : a < b) :
    (((allOddPairs M a b).filter (fun x => d ∣ x.1 ∧ (d : ℤ) ∣ x.2)).card : ℝ) ≤
      ((M : ℝ) / (d : ℝ) + 1) ^ 2 * (b - a) + 2 * ((M : ℝ) / (d : ℝ) + 1) := by
  set L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hab
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  let K : ℕ := (2 * M / d + 1) / 2
  let S : Finset (ℕ × ℤ) :=
    (Finset.range K).sigma
      (fun j => (Finset.Icc ⌈2 * ((2 * j + 1 : ℕ) : ℝ) * a⌉
                            ⌊2 * ((2 * j + 1 : ℕ) : ℝ) * b⌋).filter Odd)
    |>.map ⟨fun x => (d * (2 * x.1 + 1), (d : ℤ) * x.2), by
      rintro ⟨j₁, q₁⟩ ⟨j₂, q₂⟩ h
      simp only [Prod.mk.injEq] at h
      have hj : j₁ = j₂ := by
        have h1 : 2 * j₁ + 1 = 2 * j₂ + 1 := Nat.eq_of_mul_eq_mul_left hd h.1
        omega
      have hq : q₁ = q₂ := by
        have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hd)
        exact mul_left_cancel₀ hd0 h.2
      subst hj; subst hq; rfl⟩
  have hsub : (allOddPairs M a b).filter (fun x => d ∣ x.1 ∧ (d : ℤ) ∣ x.2) ⊆ S := by
    intro ⟨m, p⟩ hmp
    rw [Finset.mem_filter, mem_allOddPairs] at hmp
    rcases hmp with ⟨⟨⟨_, hm2, hmo⟩, ⟨hp1, hp2, hpo⟩⟩, ⟨⟨m', rfl⟩, ⟨q, rfl⟩⟩⟩
    have hm'o : Odd m' := (Nat.odd_mul.mp hmo).2
    rcases hm'o with ⟨j, rfl⟩
    have hqo : Odd q := (Int.odd_mul.mp hpo).2
    have hjK : j < K := by
      have h1 : 2 * j + 1 ≤ 2 * M / d := (Nat.le_div_iff_mul_le hd).mpr (by linarith)
      omega
    have hq1 : ⌈2 * ((2 * j + 1 : ℕ) : ℝ) * a⌉ ≤ q := by
      rw [Int.ceil_le]
      have hpa : 2 * ((d * (2 * j + 1) : ℕ) : ℝ) * a ≤ ((d : ℤ) * q : ℤ) := by
        have h1 : (⌈2 * ((d * (2 * j + 1) : ℕ) : ℝ) * a⌉ : ℝ) + 1 ≤ (((d : ℤ) * q : ℤ) : ℝ) := by
          exact_mod_cast hp1
        have h2 : 2 * ((d * (2 * j + 1) : ℕ) : ℝ) * a ≤ (⌈2 * ((d * (2 * j + 1) : ℕ) : ℝ) * a⌉ : ℝ) :=
          Int.le_ceil _
        linarith
      push_cast at hpa ⊢
      nlinarith
    have hq2 : q ≤ ⌊2 * ((2 * j + 1 : ℕ) : ℝ) * b⌋ := by
      rw [Int.le_floor]
      have hpb : (((d : ℤ) * q : ℤ) : ℝ) ≤ 2 * ((d * (2 * j + 1) : ℕ) : ℝ) * b := by
        have h1 : (((d : ℤ) * q : ℤ) : ℝ) ≤ (⌊2 * ((d * (2 * j + 1) : ℕ) : ℝ) * b⌋ : ℝ) - 1 := by
          exact_mod_cast hp2
        have h2 : (⌊2 * ((d * (2 * j + 1) : ℕ) : ℝ) * b⌋ : ℝ) ≤ 2 * ((d * (2 * j + 1) : ℕ) : ℝ) * b :=
          Int.floor_le _
        linarith
      push_cast at hpb ⊢
      nlinarith
    simp only [S, Finset.mem_map, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
      Finset.mem_Icc, Sigma.exists]
    exact ⟨j, q, ⟨hjK, ⟨hq1, hq2⟩, hqo⟩, rfl⟩
  have hcard_le : ((allOddPairs M a b).filter (fun x => d ∣ x.1 ∧ (d : ℤ) ∣ x.2)).card ≤ S.card :=
    Finset.card_le_card hsub
  have hScard : (S.card : ℝ) =
      ∑ j ∈ Finset.range K,
        (((Finset.Icc ⌈2 * ((2 * j + 1 : ℕ) : ℝ) * a⌉
                      ⌊2 * ((2 * j + 1 : ℕ) : ℝ) * b⌋).filter Odd).card : ℝ) := by
    simp only [S, Finset.card_map, Finset.card_sigma, Nat.cast_sum]
  have hterm : ∀ j ∈ Finset.range K,
      (((Finset.Icc ⌈2 * ((2 * j + 1 : ℕ) : ℝ) * a⌉
                    ⌊2 * ((2 * j + 1 : ℕ) : ℝ) * b⌋).filter Odd).card : ℝ) ≤
      ((2 * j + 1 : ℕ) : ℝ) * L + 2 := by
    intro j _
    have h1 := card_odd_Icc_le ⌈2 * ((2 * j + 1 : ℕ) : ℝ) * a⌉
                               ⌊2 * ((2 * j + 1 : ℕ) : ℝ) * b⌋
    have hceil : 2 * ((2 * j + 1 : ℕ) : ℝ) * a ≤ (⌈2 * ((2 * j + 1 : ℕ) : ℝ) * a⌉ : ℝ) :=
      Int.le_ceil _
    have hfloor : (⌊2 * ((2 * j + 1 : ℕ) : ℝ) * b⌋ : ℝ) ≤ 2 * ((2 * j + 1 : ℕ) : ℝ) * b :=
      Int.floor_le _
    have hnonneg : (0 : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) * L + 2 := by positivity
    refine le_trans h1 (max_le hnonneg ?_)
    linarith
  have hsum_le : (S.card : ℝ) ≤ (K : ℝ) ^ 2 * L + 2 * (K : ℝ) := by
    rw [hScard]
    calc ∑ j ∈ Finset.range K,
          (((Finset.Icc ⌈2 * ((2 * j + 1 : ℕ) : ℝ) * a⌉
                        ⌊2 * ((2 * j + 1 : ℕ) : ℝ) * b⌋).filter Odd).card : ℝ)
        ≤ ∑ j ∈ Finset.range K, (((2 * j + 1 : ℕ) : ℝ) * L + 2) := Finset.sum_le_sum hterm
      _ = (∑ j ∈ Finset.range K, ((2 * j + 1 : ℕ) : ℝ)) * L + 2 * (K : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]; ring
      _ = (K : ℝ) ^ 2 * L + 2 * (K : ℝ) := by
          have h1 : (∑ j ∈ Finset.range K, (2 * j + 1) : ℕ) = K ^ 2 := sum_odd_range K
          have h2 : ∑ j ∈ Finset.range K, ((2 * j + 1 : ℕ) : ℝ) = (K : ℝ) ^ 2 := by
            exact_mod_cast h1
          rw [h2]
  have hK_le : (K : ℝ) ≤ (M : ℝ) / (d : ℝ) + 1 := by
    have h1 : 2 * K ≤ 2 * M / d + 1 := Nat.mul_div_le _ 2
    have h2 : ((2 * M / d : ℕ) : ℝ) ≤ (2 * (M : ℝ)) / (d : ℝ) := by
      have hdiv : (2 * M / d) * d ≤ 2 * M := Nat.div_mul_le_self _ _
      have hdiv' : ((2 * M / d : ℕ) : ℝ) * (d : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hdiv
      exact (le_div_iff₀ hdpos).mpr hdiv'
    have h1' : 2 * (K : ℝ) ≤ ((2 * M / d : ℕ) : ℝ) + 1 := by exact_mod_cast h1
    have hdiv_eq : 2 * (M : ℝ) / (d : ℝ) = 2 * ((M : ℝ) / (d : ℝ)) := by ring
    linarith
  have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
  have hMd_nonneg : (0 : ℝ) ≤ (M : ℝ) / (d : ℝ) + 1 := by positivity
  have hK_sq : (K : ℝ) ^ 2 ≤ ((M : ℝ) / (d : ℝ) + 1) ^ 2 := by nlinarith
  have hK_sq_L : (K : ℝ) ^ 2 * L ≤ ((M : ℝ) / (d : ℝ) + 1) ^ 2 * L :=
    mul_le_mul_of_nonneg_right hK_sq (le_of_lt hL)
  have hcard_le' : (((allOddPairs M a b).filter (fun x => d ∣ x.1 ∧ (d : ℤ) ∣ x.2)).card : ℝ) ≤
      (S.card : ℝ) := by exact_mod_cast hcard_le
  linarith

private lemma card_coprimeOddPairs_ge (a b : ℝ) (hab : a < b) :
    ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M →
      (1 / 4 : ℝ) * (M : ℝ) ^ 2 * (b - a) ≤ ((coprimeOddPairs M a b).card : ℝ) := by
  set L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hab
  -- Pick K₀ so that (2 * L + 2) / (2 * K₀ + 1) ≤ L / 16
  let K₀ : ℕ := Nat.ceil (16 * (L + 1) / L) + 1
  have hK₀_bound : (2 * L + 2) / (2 * (K₀ : ℝ) + 1) ≤ L / 16 := by
    have h1 : 16 * (L + 1) / L ≤ (K₀ : ℝ) := by
      have := Nat.le_ceil (16 * (L + 1) / L)
      push_cast [K₀]
      linarith
    have h2 : 16 * (2 * L + 2) ≤ L * (2 * (K₀ : ℝ) + 1) := by
      have h3 : 16 * (L + 1) ≤ L * (K₀ : ℝ) := by
        have := (div_le_iff₀ hL).mp h1
        linarith
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  -- Total linear-in-M error constant
  let C : ℝ := (L + 3) + (2 * L + 2) * (K₀ : ℝ) + (L + 2) + (L + 12) + 1
  have hC : 0 < C := by positivity
  refine ⟨max 4 (Nat.ceil (16 * C / L) + 1), ?_⟩
  intro M hM
  have hM4 : 4 ≤ M := le_trans (le_max_left _ _) hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    have : 1 ≤ M := by omega
    exact_mod_cast this
  have hMlarge : 16 * C / L ≤ (M : ℝ) := by
    have h1 : Nat.ceil (16 * C / L) + 1 ≤ M := le_trans (le_max_right _ _) hM
    have h2 : 16 * C / L ≤ (Nat.ceil (16 * C / L) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (16 * C / L) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast h1
    linarith
  -- Partition allOddPairs into coprime and non-coprime
  let bad := (allOddPairs M a b).filter (fun x => ¬ Nat.Coprime x.2.natAbs x.1)
  have hpart : (allOddPairs M a b).card = (coprimeOddPairs M a b).card + bad.card := by
    have hunion : coprimeOddPairs M a b ∪ bad = allOddPairs M a b := by
      ext x; simp only [Finset.mem_union, coprimeOddPairs, bad, Finset.mem_filter]; tauto
    have hdisj : Disjoint (coprimeOddPairs M a b) bad := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [coprimeOddPairs, bad, Finset.mem_filter] at hx1 hx2
      exact hx2.2 hx1.2
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  -- Cover `bad` by divisors d = 2*k + 1 for k ∈ Icc 1 M
  have hbad_sub : bad ⊆ (Finset.Icc 1 M).biUnion
      (fun k => (allOddPairs M a b).filter (fun x => (2 * k + 1) ∣ x.1 ∧ ((2 * k + 1 : ℕ) : ℤ) ∣ x.2)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rcases hx with ⟨hxall, hnc⟩
    have hmem := mem_allOddPairs.mp hxall
    set d : ℕ := Nat.gcd x.2.natAbs x.1
    have hd_ne1 : d ≠ 1 := hnc
    have hd_dvd_m : d ∣ x.1 := Nat.gcd_dvd_right _ _
    have hd_dvd_p : d ∣ x.2.natAbs := Nat.gcd_dvd_left _ _
    have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_right _ (by omega)
    have hd_ge2 : 2 ≤ d := by omega
    have hd_odd : Odd d := by
      rcases hd_dvd_m with ⟨q, hq⟩
      rw [hq] at hmem
      exact (Nat.odd_mul.mp hmem.1.2.2).1
    rcases hd_odd with ⟨k, hk⟩
    have hk1 : 1 ≤ k := by omega
    have hd_le_m : d ≤ x.1 := Nat.le_of_dvd (by omega) hd_dvd_m
    have hkM : k ≤ M := by omega
    rw [Finset.mem_biUnion]
    refine ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkM⟩, Finset.mem_filter.mpr ⟨hxall, ?_, ?_⟩⟩
    · rwa [← hk]
    · rw [← hk]
      exact Int.ofNat_dvd_left.mpr hd_dvd_p
  have hbad_card : (bad.card : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 M,
        (((allOddPairs M a b).filter
          (fun x => (2 * k + 1) ∣ x.1 ∧ ((2 * k + 1 : ℕ) : ℤ) ∣ x.2)).card : ℝ) := by
    have h1 : bad.card ≤ ∑ k ∈ Finset.Icc 1 M,
        ((allOddPairs M a b).filter
          (fun x => (2 * k + 1) ∣ x.1 ∧ ((2 * k + 1 : ℕ) : ℤ) ∣ x.2)).card :=
      le_trans (Finset.card_le_card hbad_sub) Finset.card_biUnion_le
    exact_mod_cast h1
  have hbad_sum : (bad.card : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 M,
        (((M : ℝ) / (2 * (k : ℝ) + 1) + 1) ^ 2 * L + 2 * ((M : ℝ) / (2 * (k : ℝ) + 1) + 1)) := by
    refine le_trans hbad_card (Finset.sum_le_sum ?_)
    intro k _
    have h := card_divisible_pairs_le M (2 * k + 1) (by omega) a b hab
    push_cast at h
    exact h
  -- Expand the sum into three parts: 1/d^2, 1/d, and constant
  have hbad_expand :
      ∑ k ∈ Finset.Icc 1 M,
        (((M : ℝ) / (2 * (k : ℝ) + 1) + 1) ^ 2 * L + 2 * ((M : ℝ) / (2 * (k : ℝ) + 1) + 1)) =
      (M : ℝ) ^ 2 * L * (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2)) +
      (2 * L + 2) * (∑ k ∈ Finset.Icc 1 M, (M : ℝ) / (2 * (k : ℝ) + 1)) +
      (L + 2) * (M : ℝ) := by
    have hterm_eq : ∀ k ∈ Finset.Icc 1 M,
        (((M : ℝ) / (2 * (k : ℝ) + 1) + 1) ^ 2 * L + 2 * ((M : ℝ) / (2 * (k : ℝ) + 1) + 1)) =
        (M : ℝ) ^ 2 * L * ((1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2)) +
        (2 * L + 2) * ((M : ℝ) / (2 * (k : ℝ) + 1)) +
        (L + 2) := by
      intro k _
      have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      field_simp
      ring
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc]
    have hcard_Icc : M + 1 - 1 = M := by omega
    rw [hcard_Icc, nsmul_eq_mul]
    ring
  -- Bound ∑_{k=1}^M M / (2k + 1) ≤ K₀ * M + M^2 / (2 * K₀ + 1)
  have hmid_bound : ∑ k ∈ Finset.Icc 1 M, (M : ℝ) / (2 * (k : ℝ) + 1) ≤
      (K₀ : ℝ) * (M : ℝ) + (M : ℝ) ^ 2 / (2 * (K₀ : ℝ) + 1) := by
    have hsplit : ∑ k ∈ Finset.Icc 1 M, (M : ℝ) / (2 * (k : ℝ) + 1) =
        ∑ k ∈ (Finset.Icc 1 M).filter (· ≤ K₀), (M : ℝ) / (2 * (k : ℝ) + 1) +
        ∑ k ∈ (Finset.Icc 1 M).filter (fun k => ¬ k ≤ K₀), (M : ℝ) / (2 * (k : ℝ) + 1) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    have hpart1 : ∑ k ∈ (Finset.Icc 1 M).filter (· ≤ K₀), (M : ℝ) / (2 * (k : ℝ) + 1) ≤
        (K₀ : ℝ) * (M : ℝ) := by
      calc ∑ k ∈ (Finset.Icc 1 M).filter (· ≤ K₀), (M : ℝ) / (2 * (k : ℝ) + 1)
          ≤ ∑ _k ∈ (Finset.Icc 1 M).filter (· ≤ K₀), (M : ℝ) := by
            refine Finset.sum_le_sum (fun k _ => ?_)
            exact div_le_self (Nat.cast_nonneg M) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        _ = (((Finset.Icc 1 M).filter (· ≤ K₀)).card : ℝ) * (M : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K₀ : ℝ) * (M : ℝ) := by
            have hsub : (Finset.Icc 1 M).filter (· ≤ K₀) ⊆ Finset.Icc 1 K₀ := by
              intro k hk
              rw [Finset.mem_filter, Finset.mem_Icc] at hk
              exact Finset.mem_Icc.mpr ⟨hk.1.1, hk.2⟩
            have hc : ((Finset.Icc 1 M).filter (· ≤ K₀)).card ≤ K₀ := by
              calc ((Finset.Icc 1 M).filter (· ≤ K₀)).card
                  ≤ (Finset.Icc 1 K₀).card := Finset.card_le_card hsub
                _ = K₀ := by rw [Nat.card_Icc]; omega
            have hc' : (((Finset.Icc 1 M).filter (· ≤ K₀)).card : ℝ) ≤ (K₀ : ℝ) := by
              exact_mod_cast hc
            nlinarith
    have hpart2 : ∑ k ∈ (Finset.Icc 1 M).filter (fun k => ¬ k ≤ K₀), (M : ℝ) / (2 * (k : ℝ) + 1) ≤
        (M : ℝ) ^ 2 / (2 * (K₀ : ℝ) + 1) := by
      calc ∑ k ∈ (Finset.Icc 1 M).filter (fun k => ¬ k ≤ K₀), (M : ℝ) / (2 * (k : ℝ) + 1)
          ≤ ∑ _k ∈ (Finset.Icc 1 M).filter (fun k => ¬ k ≤ K₀), (M : ℝ) / (2 * (K₀ : ℝ) + 1) := by
            refine Finset.sum_le_sum (fun k hk => ?_)
            rw [Finset.mem_filter] at hk
            have hkgt : K₀ < k := Nat.lt_of_not_le hk.2
            have hkgt' : (K₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_of_lt hkgt)
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity) (by linarith)
        _ = (((Finset.Icc 1 M).filter (fun k => ¬ k ≤ K₀)).card : ℝ) *
            ((M : ℝ) / (2 * (K₀ : ℝ) + 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M : ℝ) * ((M : ℝ) / (2 * (K₀ : ℝ) + 1)) := by
            have hc : ((Finset.Icc 1 M).filter (fun k => ¬ k ≤ K₀)).card ≤ M := by
              calc ((Finset.Icc 1 M).filter (fun k => ¬ k ≤ K₀)).card
                  ≤ (Finset.Icc 1 M).card := Finset.card_filter_le _ _
                _ = M := by rw [Nat.card_Icc]; omega
            have hc' : (((Finset.Icc 1 M).filter (fun k => ¬ k ≤ K₀)).card : ℝ) ≤ (M : ℝ) := by
              exact_mod_cast hc
            have hnonneg : (0 : ℝ) ≤ (M : ℝ) / (2 * (K₀ : ℝ) + 1) := by positivity
            nlinarith
        _ = (M : ℝ) ^ 2 / (2 * (K₀ : ℝ) + 1) := by ring
    linarith
  have hsq_bound := sum_inv_odd_sq_le M
  have hbad_final : (bad.card : ℝ) ≤
      (5 / 16 : ℝ) * (M : ℝ) ^ 2 * L + ((2 * L + 2) * (K₀ : ℝ) + (L + 2)) * (M : ℝ) := by
    rw [hbad_expand] at hbad_sum
    have h1 : (M : ℝ) ^ 2 * L * (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2)) ≤
        (M : ℝ) ^ 2 * L * (1 / 4) := mul_le_mul_of_nonneg_left hsq_bound (by positivity)
    have h2 : (2 * L + 2) * (∑ k ∈ Finset.Icc 1 M, (M : ℝ) / (2 * (k : ℝ) + 1)) ≤
        (2 * L + 2) * ((K₀ : ℝ) * (M : ℝ) + (M : ℝ) ^ 2 / (2 * (K₀ : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hmid_bound (by positivity)
    have h3 : (2 * L + 2) * ((M : ℝ) ^ 2 / (2 * (K₀ : ℝ) + 1)) =
        ((2 * L + 2) / (2 * (K₀ : ℝ) + 1)) * (M : ℝ) ^ 2 := by ring
    have h4 : ((2 * L + 2) / (2 * (K₀ : ℝ) + 1)) * (M : ℝ) ^ 2 ≤ (L / 16) * (M : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hK₀_bound (by positivity)
    linarith
  have hall := card_allOddPairs_ge M hM4 a b hab
  have hpart' : ((allOddPairs M a b).card : ℝ) =
      ((coprimeOddPairs M a b).card : ℝ) + (bad.card : ℝ) := by exact_mod_cast hpart
  have hCM : 16 * C ≤ (M : ℝ) * L := (div_le_iff₀ hL).mp hMlarge
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  nlinarith

private lemma pairwiseDisjoint_approxInterval {δ : ℝ} (hδ : δ ≤ 1 / 4)
    {M : ℕ} (hM : 1 ≤ M) (a b : ℝ) :
    Set.PairwiseDisjoint (coprimeOddPairs M a b : Set (ℕ × ℤ))
      (fun x => approxInterval δ x.1 x.2) := by
  intro x hx y hy hxy
  rw [Finset.mem_coe] at hx hy
  unfold coprimeOddPairs at hx hy
  rw [Finset.mem_filter] at hx hy
  have hxm := mem_allOddPairs.mp hx.1
  have hym := mem_allOddPairs.mp hy.1
  have hxpos : (0 : ℝ) < (x.1 : ℝ) := by
    have : 1 ≤ x.1 := le_trans hM hxm.1.1
    exact_mod_cast this
  have hypos : (0 : ℝ) < (y.1 : ℝ) := by
    have : 1 ≤ y.1 := le_trans hM hym.1.1
    exact_mod_cast this
  -- Show x.2 * y.1 ≠ y.2 * x.1 in ℤ
  have hcross : x.2 * (y.1 : ℤ) ≠ y.2 * (x.1 : ℤ) := by
    intro heq
    have habs : x.2.natAbs * y.1 = y.2.natAbs * x.1 := by
      have h1 : (x.2 * (y.1 : ℤ)).natAbs = (y.2 * (x.1 : ℤ)).natAbs := congrArg Int.natAbs heq
      simpa [Int.natAbs_mul] using h1
    have h1 : x.1 ∣ y.1 := by
      have hdvd : x.1 ∣ x.2.natAbs * y.1 := by rw [habs]; exact dvd_mul_left _ _
      exact (hx.2.symm.dvd_of_dvd_mul_left hdvd)
    have h2 : y.1 ∣ x.1 := by
      have hdvd : y.1 ∣ y.2.natAbs * x.1 := by rw [← habs]; exact dvd_mul_left _ _
      exact (hy.2.symm.dvd_of_dvd_mul_left hdvd)
    have hm_eq : x.1 = y.1 := Nat.dvd_antisymm h1 h2
    have hp_eq : x.2 = y.2 := by
      rw [hm_eq] at heq
      have hy0 : (y.1 : ℤ) ≠ 0 := by
        have : 1 ≤ y.1 := le_trans hM hym.1.1
        omega
      exact mul_right_cancel₀ hy0 heq
    exact hxy (Prod.ext hm_eq hp_eq)
  have hdiff_ge : (1 : ℝ) / (8 * (M : ℝ) ^ 2) ≤
      |(x.2 : ℝ) / (2 * (x.1 : ℝ)) - (y.2 : ℝ) / (2 * (y.1 : ℝ))| := by
    have h1 : (1 : ℤ) ≤ |x.2 * (y.1 : ℤ) - y.2 * (x.1 : ℤ)| :=
      Int.one_le_abs (sub_ne_zero.mpr hcross)
    have h1' : (1 : ℝ) ≤ |(x.2 : ℝ) * (y.1 : ℝ) - (y.2 : ℝ) * (x.1 : ℝ)| := by
      have hcast : ((1 : ℤ) : ℝ) ≤ ((|x.2 * (y.1 : ℤ) - y.2 * (x.1 : ℤ)| : ℤ) : ℝ) :=
        Int.cast_le.mpr h1
      simpa [Int.cast_abs, Int.cast_sub, Int.cast_mul] using hcast
    have hfrac : (x.2 : ℝ) / (2 * (x.1 : ℝ)) - (y.2 : ℝ) / (2 * (y.1 : ℝ)) =
        ((x.2 : ℝ) * (y.1 : ℝ) - (y.2 : ℝ) * (x.1 : ℝ)) / (2 * (x.1 : ℝ) * (y.1 : ℝ)) := by
      field_simp
    have hden_pos : (0 : ℝ) < 2 * (x.1 : ℝ) * (y.1 : ℝ) := by positivity
    rw [hfrac, abs_div, abs_of_pos hden_pos]
    have hxle : (x.1 : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hxm.1.2.1
    have hyle : (y.1 : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hym.1.2.1
    have hprod_le : 2 * (x.1 : ℝ) * (y.1 : ℝ) ≤ 8 * (M : ℝ) ^ 2 := by nlinarith
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    calc (1 : ℝ) / (8 * (M : ℝ) ^ 2)
        ≤ 1 / (2 * (x.1 : ℝ) * (y.1 : ℝ)) := one_div_le_one_div_of_le hden_pos hprod_le
      _ ≤ |(x.2 : ℝ) * (y.1 : ℝ) - (y.2 : ℝ) * (x.1 : ℝ)| / (2 * (x.1 : ℝ) * (y.1 : ℝ)) :=
          div_le_div_of_nonneg_right h1' (le_of_lt hden_pos)
  have hr_le : δ / (4 * (x.1 : ℝ) ^ 2) + δ / (4 * (y.1 : ℝ) ^ 2) ≤ 1 / (8 * (M : ℝ) ^ 2) := by
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hxge : (M : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast hxm.1.1
    have hyge : (M : ℝ) ≤ (y.1 : ℝ) := by exact_mod_cast hym.1.1
    have h1 : δ / (4 * (x.1 : ℝ) ^ 2) ≤ (1 / 4) / (4 * (M : ℝ) ^ 2) := by
      by_cases hδ0 : 0 ≤ δ
      · calc δ / (4 * (x.1 : ℝ) ^ 2)
            ≤ (1 / 4) / (4 * (x.1 : ℝ) ^ 2) := div_le_div_of_nonneg_right hδ (by positivity)
          _ ≤ (1 / 4) / (4 * (M : ℝ) ^ 2) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      · push Not at hδ0
        have hneg : δ / (4 * (x.1 : ℝ) ^ 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_lt hδ0) (by positivity)
        have hpos : (0 : ℝ) ≤ (1 / 4) / (4 * (M : ℝ) ^ 2) := by positivity
        linarith
    have h2 : δ / (4 * (y.1 : ℝ) ^ 2) ≤ (1 / 4) / (4 * (M : ℝ) ^ 2) := by
      by_cases hδ0 : 0 ≤ δ
      · calc δ / (4 * (y.1 : ℝ) ^ 2)
            ≤ (1 / 4) / (4 * (y.1 : ℝ) ^ 2) := div_le_div_of_nonneg_right hδ (by positivity)
          _ ≤ (1 / 4) / (4 * (M : ℝ) ^ 2) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      · push Not at hδ0
        have hneg : δ / (4 * (y.1 : ℝ) ^ 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_lt hδ0) (by positivity)
        have hpos : (0 : ℝ) ≤ (1 / 4) / (4 * (M : ℝ) ^ 2) := by positivity
        linarith
    have hsum : (1 / 4 : ℝ) / (4 * (M : ℝ) ^ 2) + (1 / 4 : ℝ) / (4 * (M : ℝ) ^ 2) =
        1 / (8 * (M : ℝ) ^ 2) := by ring
    linarith
  rw [Function.onFun, Set.disjoint_left]
  intro z hzx hzy
  unfold approxInterval at hzx hzy
  rw [Set.mem_Ioo] at hzx hzy
  have h1 : |z - (x.2 : ℝ) / (2 * (x.1 : ℝ))| < δ / (4 * (x.1 : ℝ) ^ 2) :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  have h2 : |z - (y.2 : ℝ) / (2 * (y.1 : ℝ))| < δ / (4 * (y.1 : ℝ) ^ 2) :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  have htri : |(x.2 : ℝ) / (2 * (x.1 : ℝ)) - (y.2 : ℝ) / (2 * (y.1 : ℝ))| ≤
      |z - (x.2 : ℝ) / (2 * (x.1 : ℝ))| + |z - (y.2 : ℝ) / (2 * (y.1 : ℝ))| := by
    calc |(x.2 : ℝ) / (2 * (x.1 : ℝ)) - (y.2 : ℝ) / (2 * (y.1 : ℝ))|
        = |(z - (y.2 : ℝ) / (2 * (y.1 : ℝ))) - (z - (x.2 : ℝ) / (2 * (x.1 : ℝ)))| := by ring_nf
      _ ≤ |z - (y.2 : ℝ) / (2 * (y.1 : ℝ))| + |z - (x.2 : ℝ) / (2 * (x.1 : ℝ))| := abs_sub _ _
      _ = |z - (x.2 : ℝ) / (2 * (x.1 : ℝ))| + |z - (y.2 : ℝ) / (2 * (y.1 : ℝ))| := add_comm _ _
  linarith

private lemma volume_goodApproxSet_inter_Ioo_ge {δ : ℝ} (hδpos : 0 < δ) (hδle : δ ≤ 1 / 4)
    (M₀ : ℕ) {a b : ℝ} (hab : a < b) :
    ENNReal.ofReal ((δ / 32) * (b - a)) ≤ volume (goodApproxSet δ M₀ ∩ Set.Ioo a b) := by
  obtain ⟨M₁, hM₁⟩ := card_coprimeOddPairs_ge a b hab
  set M : ℕ := max (max M₀ 1) M₁
  have hM0 : M₀ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hMpos1 : 1 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM1' : M₁ ≤ M := le_max_right _ _
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos1
  have hsub : (⋃ x ∈ coprimeOddPairs M a b, approxInterval δ x.1 x.2) ⊆
      goodApproxSet δ M₀ ∩ Set.Ioo a b := by
    intro z hz
    simp only [Set.mem_iUnion, exists_prop] at hz
    rcases hz with ⟨⟨m, p⟩, hmp, hzint⟩
    unfold coprimeOddPairs at hmp
    rw [Finset.mem_filter] at hmp
    have hmem := mem_allOddPairs.mp hmp.1
    refine ⟨?_, ?_⟩
    · unfold goodApproxSet
      simp only [Set.mem_iUnion]
      exact ⟨m, le_trans hM0 hmem.1.1, hmem.1.2.2, p, hmem.2.2.2, hzint⟩
    · unfold approxInterval at hzint
      rw [Set.mem_Ioo] at hzint ⊢
      have hmpos : (0 : ℝ) < (m : ℝ) := by
        have : 1 ≤ m := le_trans hMpos1 hmem.1.1
        exact_mod_cast this
      have hmge1 : (1 : ℝ) ≤ (m : ℝ) := by
        have : 1 ≤ m := le_trans hMpos1 hmem.1.1
        exact_mod_cast this
      have hpa : 2 * (m : ℝ) * a + 1 ≤ (p : ℝ) := by
        have h1 : (⌈2 * (m : ℝ) * a⌉ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hmem.2.1
        have h2 : 2 * (m : ℝ) * a ≤ (⌈2 * (m : ℝ) * a⌉ : ℝ) := Int.le_ceil _
        linarith
      have hpb : (p : ℝ) ≤ 2 * (m : ℝ) * b - 1 := by
        have h1 : (p : ℝ) ≤ (⌊2 * (m : ℝ) * b⌋ : ℝ) - 1 := by exact_mod_cast hmem.2.2.1
        have h2 : (⌊2 * (m : ℝ) * b⌋ : ℝ) ≤ 2 * (m : ℝ) * b := Int.floor_le _
        linarith
      have hsmall : δ / (4 * (m : ℝ) ^ 2) < 1 / (2 * (m : ℝ)) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hlow : a + 1 / (2 * (m : ℝ)) ≤ (p : ℝ) / (2 * (m : ℝ)) := by
        calc a + 1 / (2 * (m : ℝ))
            = (2 * (m : ℝ) * a + 1) / (2 * (m : ℝ)) := by field_simp
          _ ≤ (p : ℝ) / (2 * (m : ℝ)) := div_le_div_of_nonneg_right hpa (by positivity)
      have hhigh : (p : ℝ) / (2 * (m : ℝ)) ≤ b - 1 / (2 * (m : ℝ)) := by
        calc (p : ℝ) / (2 * (m : ℝ))
            ≤ (2 * (m : ℝ) * b - 1) / (2 * (m : ℝ)) := div_le_div_of_nonneg_right hpb (by positivity)
          _ = b - 1 / (2 * (m : ℝ)) := by field_simp
      exact ⟨by linarith, by linarith⟩
  have hdisj := pairwiseDisjoint_approxInterval hδle hMpos1 a b
  have hmeas : ∀ x ∈ coprimeOddPairs M a b, MeasurableSet (approxInterval δ x.1 x.2) := by
    intro _ _
    exact measurableSet_Ioo
  have hvol_union : volume (⋃ x ∈ coprimeOddPairs M a b, approxInterval δ x.1 x.2) =
      ∑ x ∈ coprimeOddPairs M a b, volume (approxInterval δ x.1 x.2) :=
    measure_biUnion_finset hdisj hmeas
  have hterm_ge : ∀ x ∈ coprimeOddPairs M a b,
      ENNReal.ofReal (δ / (8 * (M : ℝ) ^ 2)) ≤ volume (approxInterval δ x.1 x.2) := by
    intro x hx
    unfold coprimeOddPairs at hx
    rw [Finset.mem_filter] at hx
    have hmem := mem_allOddPairs.mp hx.1
    have hxpos : (0 : ℝ) < (x.1 : ℝ) := by
      have : 1 ≤ x.1 := le_trans hMpos1 hmem.1.1
      exact_mod_cast this
    have hxle : (x.1 : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hmem.1.2.1
    unfold approxInterval
    rw [Real.volume_Ioo]
    apply ENNReal.ofReal_le_ofReal
    have hlen : ((x.2 : ℝ) / (2 * (x.1 : ℝ)) + δ / (4 * (x.1 : ℝ) ^ 2)) -
        ((x.2 : ℝ) / (2 * (x.1 : ℝ)) - δ / (4 * (x.1 : ℝ) ^ 2)) = δ / (2 * (x.1 : ℝ) ^ 2) := by
      ring
    rw [hlen]
    exact div_le_div_of_nonneg_left (le_of_lt hδpos) (by positivity) (by nlinarith)
  calc ENNReal.ofReal ((δ / 32) * (b - a))
      = ENNReal.ofReal (((1 / 4 : ℝ) * (M : ℝ) ^ 2 * (b - a)) * (δ / (8 * (M : ℝ) ^ 2))) := by
        congr 1; field_simp; ring
    _ ≤ ENNReal.ofReal (((coprimeOddPairs M a b).card : ℝ) * (δ / (8 * (M : ℝ) ^ 2))) := by
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_right (hM₁ M hM1') (by positivity)
    _ = ((coprimeOddPairs M a b).card : ENNReal) * ENNReal.ofReal (δ / (8 * (M : ℝ) ^ 2)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ = ∑ _x ∈ coprimeOddPairs M a b, ENNReal.ofReal (δ / (8 * (M : ℝ) ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ coprimeOddPairs M a b, volume (approxInterval δ x.1 x.2) :=
        Finset.sum_le_sum hterm_ge
    _ = volume (⋃ x ∈ coprimeOddPairs M a b, approxInterval δ x.1 x.2) := hvol_union.symm
    _ ≤ volume (goodApproxSet δ M₀ ∩ Set.Ioo a b) := measure_mono hsub

private lemma ae_mem_goodApproxSet {δ : ℝ} (hδpos : 0 < δ) (hδle : δ ≤ 1 / 4) (M₀ : ℕ) :
    ∀ᵐ α : ℝ, α ∈ goodApproxSet δ M₀ := by
  rw [ae_iff]
  set S : Set ℝ := (goodApproxSet δ M₀)ᶜ
  change volume S = 0
  by_contra hS0
  have hne : (ae (volume.restrict S)).NeBot := by
    rw [ae_neBot]
    intro hzero
    exact hS0 (Measure.restrict_eq_zero.mp hzero)
  have hdens := IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (μ := (volume : Measure ℝ)) S 1
  obtain ⟨x, hx⟩ := hdens.exists
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n => by positivity
  have hr_tendsto : Tendsto r atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hr_pos⟩
  have hx_mem : ∀ᶠ n in atTop, x ∈ Metric.closedBall x (1 * r n) := by
    refine Eventually.of_forall (fun n => ?_)
    rw [Metric.mem_closedBall, dist_self, one_mul]
    exact le_of_lt (hr_pos n)
  have hlim := hx (fun _ => x) r hr_tendsto hx_mem
  have hbound : ∀ n : ℕ,
      volume (S ∩ Metric.closedBall x (r n)) / volume (Metric.closedBall x (r n)) ≤
      ENNReal.ofReal (1 - δ / 32) := by
    intro n
    have hcb : Metric.closedBall x (r n) = Set.Icc (x - r n) (x + r n) := Real.closedBall_eq_Icc
    have hvol_cb : volume (Metric.closedBall x (r n)) = ENNReal.ofReal (2 * r n) := by
      rw [hcb, Real.volume_Icc]
      congr 1; ring
    have hdisj : Disjoint (S ∩ Metric.closedBall x (r n))
        (goodApproxSet δ M₀ ∩ Set.Ioo (x - r n) (x + r n)) := by
      rw [Set.disjoint_left]
      intro z hz1 hz2
      exact hz1.1 hz2.1
    have hunion_sub : (S ∩ Metric.closedBall x (r n)) ∪
        (goodApproxSet δ M₀ ∩ Set.Ioo (x - r n) (x + r n)) ⊆
        Metric.closedBall x (r n) := by
      refine Set.union_subset Set.inter_subset_right ?_
      intro z hz
      rw [hcb]
      exact Set.Ioo_subset_Icc_self hz.2
    have hmeas_U : MeasurableSet (goodApproxSet δ M₀ ∩ Set.Ioo (x - r n) (x + r n)) :=
      (isOpen_goodApproxSet δ M₀).measurableSet.inter measurableSet_Ioo
    have hadd : volume (S ∩ Metric.closedBall x (r n)) +
        volume (goodApproxSet δ M₀ ∩ Set.Ioo (x - r n) (x + r n)) ≤
        volume (Metric.closedBall x (r n)) := by
      rw [← measure_union hdisj hmeas_U]
      exact measure_mono hunion_sub
    have hU_ge := volume_goodApproxSet_inter_Ioo_ge hδpos hδle M₀
      (a := x - r n) (b := x + r n) (by linarith [hr_pos n])
    have hlen_eq : (x + r n) - (x - r n) = 2 * r n := by ring
    rw [hlen_eq] at hU_ge
    have hS_le : volume (S ∩ Metric.closedBall x (r n)) ≤
        ENNReal.ofReal ((1 - δ / 32) * (2 * r n)) := by
      have h1 : volume (S ∩ Metric.closedBall x (r n)) + ENNReal.ofReal ((δ / 32) * (2 * r n)) ≤
          ENNReal.ofReal (2 * r n) := by
        rw [← hvol_cb]
        exact le_trans (add_le_add le_rfl hU_ge) hadd
      have h2 : ENNReal.ofReal (2 * r n) =
          ENNReal.ofReal ((1 - δ / 32) * (2 * r n)) + ENNReal.ofReal ((δ / 32) * (2 * r n)) := by
        rw [← ENNReal.ofReal_add (by nlinarith [hr_pos n]) (by nlinarith [hr_pos n])]
        congr 1; ring
      rw [h2] at h1
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h1
    rw [hvol_cb]
    have hpos_vol : volume (Metric.closedBall x (r n)) ≠ 0 := by
      rw [hvol_cb, ne_eq, ENNReal.ofReal_eq_zero]
      linarith [hr_pos n]
    rw [hvol_cb] at hpos_vol
    calc volume (S ∩ Metric.closedBall x (r n)) / ENNReal.ofReal (2 * r n)
        ≤ ENNReal.ofReal ((1 - δ / 32) * (2 * r n)) / ENNReal.ofReal (2 * r n) :=
          ENNReal.div_le_div_right hS_le _
      _ = ENNReal.ofReal (1 - δ / 32) * ENNReal.ofReal (2 * r n) / ENNReal.ofReal (2 * r n) := by
          rw [ENNReal.ofReal_mul (by linarith)]
      _ = ENNReal.ofReal (1 - δ / 32) :=
          ENNReal.mul_div_cancel_right hpos_vol ENNReal.ofReal_ne_top
  have h1_le : (1 : ENNReal) ≤ ENNReal.ofReal (1 - δ / 32) :=
    le_of_tendsto hlim (Eventually.of_forall hbound)
  have hlt : ENNReal.ofReal (1 - δ / 32) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by linarith)
  exact not_lt_of_ge h1_le hlt

/-! ### Part 3: Deterministic obstruction for good irrational `α` -/

private lemma not_mem_two_nsmul_of_approx {α : ℝ} {ε : ℕ → ℝ}
    {N₀ N₁ m : ℕ} {η δ : ℝ} {p : ℤ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 4) (hδ_le : δ ≤ η)
    (hε0 : ∀ n : ℕ, N₀ ≤ n → ε n < 1 / 8)
    (hε1 : ∀ n : ℕ, N₁ ≤ n → ε n < η / 2)
    (hsmall : ∀ a : ℕ, 1 ≤ a → a < N₀ → distToNearestInt (α * (a : ℝ) ^ 2) ≤ 1 / 2 - η)
    (hm_ge : N₀ + N₁ ≤ m) (hm_odd : Odd m) (hp_odd : Odd p)
    (happrox : |2 * (m : ℝ) * α - (p : ℝ)| < δ / (2 * (m : ℝ))) :
    m ∉ (2 : ℕ) • recurrenceSet α ε := by
  intro hm_mem
  rw [two_nsmul, Set.mem_add] at hm_mem
  rcases hm_mem with ⟨a, ha, b, hb, hab⟩
  rcases ha with ⟨ha1, ha_dist⟩
  rcases hb with ⟨hb1, hb_dist⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 1 ≤ m := by omega
    exact_mod_cast this
  -- Compute lower bound on distToNearestInt (α * b^2 - α * a^2)
  have hmp_odd : Odd ((m : ℤ) * p) := by
    have hm_int_odd : Odd (m : ℤ) := by
      rcases hm_odd with ⟨j, rfl⟩
      exact ⟨(j : ℤ), by push_cast; ring⟩
    exact hm_int_odd.mul hp_odd
  rcases hmp_odd with ⟨q, hq⟩
  have hident : α * (b : ℝ) ^ 2 - α * (a : ℝ) ^ 2 =
      (((q - (a : ℤ) * p : ℤ) : ℝ) + 1 / 2) +
      ((m : ℝ) / 2 - (a : ℝ)) * (2 * (m : ℝ) * α - (p : ℝ)) := by
    have hba : (b : ℝ) = (m : ℝ) - (a : ℝ) := by
      have : (a : ℝ) + (b : ℝ) = (m : ℝ) := by exact_mod_cast hab
      linarith
    have hq' : (m : ℝ) * (p : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hq
    rw [hba]
    push_cast
    linear_combination (1 / 2 : ℝ) * hq'
  have hr_bound : |((m : ℝ) / 2 - (a : ℝ)) * (2 * (m : ℝ) * α - (p : ℝ))| ≤ δ / 4 := by
    rw [abs_mul]
    have ha_le : (a : ℝ) ≤ (m : ℝ) := by
      have : a ≤ m := by omega
      exact_mod_cast this
    have ha_nonneg : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    have hhalf_le : |(m : ℝ) / 2 - (a : ℝ)| ≤ (m : ℝ) / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc |(m : ℝ) / 2 - (a : ℝ)| * |2 * (m : ℝ) * α - (p : ℝ)|
        ≤ ((m : ℝ) / 2) * (δ / (2 * (m : ℝ))) := by
          exact mul_le_mul hhalf_le (le_of_lt happrox) (abs_nonneg _) (by positivity)
      _ = δ / 4 := by field_simp; ring
  have hlower : 1 / 2 - η / 4 ≤ distToNearestInt (α * (b : ℝ) ^ 2 - α * (a : ℝ) ^ 2) := by
    rw [hident]
    have h := distToNearestInt_half_add_int_ge (q - (a : ℤ) * p)
      (((m : ℝ) / 2 - (a : ℝ)) * (2 * (m : ℝ) * α - (p : ℝ)))
    linarith
  have hupper : distToNearestInt (α * (b : ℝ) ^ 2 - α * (a : ℝ) ^ 2) ≤
      distToNearestInt (α * (b : ℝ) ^ 2) + distToNearestInt (α * (a : ℝ) ^ 2) :=
    distToNearestInt_sub_le _ _
  -- Case split on whether a < N₀, b < N₀, or both ≥ N₀
  by_cases haN : a < N₀
  · have hbN1 : N₁ ≤ b := by omega
    have h1 := hsmall a ha1 haN
    have h2 := lt_trans hb_dist (hε1 b hbN1)
    linarith
  · push Not at haN
    by_cases hbN : b < N₀
    · have haN1 : N₁ ≤ a := by omega
      have h1 := hsmall b hb1 hbN
      have h2 := lt_trans ha_dist (hε1 a haN1)
      linarith
    · push Not at hbN
      have h1 := lt_trans ha_dist (hε0 a haN)
      have h2 := lt_trans hb_dist (hε0 b hbN)
      linarith

end Helpers

theorem erdos_1147.variants.almost_every : ∀ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) →
    ∀ᵐ α : ℝ, 0 < α → ¬ (recurrenceSet α ε).IsAsymptoticAddBasisOfOrder 2 := by
  intro ε hε
  -- Almost every α is irrational and belongs to goodApproxSet (1 / (4 * (k + 1))) M₀ for all k, M₀
  have hirrat : ∀ᵐ α : ℝ, Irrational α := by
    rw [ae_iff]
    have hsub : {α : ℝ | ¬ Irrational α} ⊆ Set.range ((↑) : ℚ → ℝ) := by
      intro α hα
      unfold Irrational at hα
      exact not_not.mp hα
    exact measure_mono_null hsub (Set.Countable.measure_zero (Set.countable_range _) _)
  have hgood : ∀ᵐ α : ℝ, ∀ k : ℕ, ∀ M₀ : ℕ, α ∈ goodApproxSet (1 / (4 * ((k : ℝ) + 1))) M₀ := by
    rw [ae_all_iff]
    intro k
    rw [ae_all_iff]
    intro M₀
    refine ae_mem_goodApproxSet (by positivity) ?_ M₀
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  filter_upwards [hirrat, hgood] with α hα_irr hα_good _
  -- Step 1: pick N₀ ≥ 1 such that ε n < 1/8 for all n ≥ N₀
  have hε_ev0 : ∀ᶠ n in atTop, ε n < 1 / 8 :=
    hε.eventually (gt_mem_nhds (by norm_num))
  rw [Filter.eventually_atTop] at hε_ev0
  obtain ⟨N₀', hN₀'⟩ := hε_ev0
  set N₀ : ℕ := max N₀' 1
  have hε0 : ∀ n, N₀ ≤ n → ε n < 1 / 8 := fun n hn => hN₀' n (le_trans (le_max_left _ _) hn)
  -- Step 2: find η ∈ (0, 1/4] such that distToNearestInt (α * a^2) ≤ 1/2 - η for 1 ≤ a < N₀
  have hgap : ∀ a : ℕ, 1 ≤ a → distToNearestInt (α * (a : ℝ) ^ 2) < 1 / 2 := by
    intro a ha1
    apply distToNearestInt_lt_half_of_not_int_two_mul
    intro k hk
    have ha_ne : (2 * (a : ℤ) ^ 2 : ℚ) ≠ 0 := by
      have : a ≠ 0 := by omega
      positivity
    apply hα_irr
    refine ⟨(k : ℚ) / (2 * (a : ℤ) ^ 2 : ℚ), ?_⟩
    have hk' : (2 * ((a : ℝ) ^ 2)) * α = (k : ℝ) := by linarith
    push_cast
    rw [div_eq_iff (by positivity)]
    linarith
  let F : Finset ℕ := Finset.Ico 1 N₀
  have hη_exists : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧
      ∀ a : ℕ, 1 ≤ a → a < N₀ → distToNearestInt (α * (a : ℝ) ^ 2) ≤ 1 / 2 - η := by
    by_cases hF : F.Nonempty
    · let g : ℕ → ℝ := fun a => 1 / 2 - distToNearestInt (α * (a : ℝ) ^ 2)
      obtain ⟨a₀, ha₀F, ha₀_min⟩ := F.exists_min_image g hF
      have hg_pos : 0 < g a₀ := sub_pos.mpr (hgap a₀ (Finset.mem_Ico.mp ha₀F).1)
      refine ⟨min (1 / 4) (g a₀), lt_min (by norm_num) hg_pos, min_le_left _ _, ?_⟩
      intro a ha1 haN
      have haF : a ∈ F := Finset.mem_Ico.mpr ⟨ha1, haN⟩
      have hle : g a₀ ≤ g a := ha₀_min a haF
      have hmin : min (1 / 4) (g a₀) ≤ g a₀ := min_le_right _ _
      dsimp only [g] at hle hmin
      linarith
    · refine ⟨1 / 4, by norm_num, le_rfl, ?_⟩
      intro a ha1 haN
      exact absurd ⟨a, Finset.mem_Ico.mpr ⟨ha1, haN⟩⟩ hF
  obtain ⟨η, hη_pos, hη_le, hsmall⟩ := hη_exists
  -- Step 3: pick N₁ so that ε n < η / 2 for all n ≥ N₁
  have hε_ev1 : ∀ᶠ n in atTop, ε n < η / 2 :=
    hε.eventually (gt_mem_nhds (by linarith))
  rw [Filter.eventually_atTop] at hε_ev1
  obtain ⟨N₁, hε1⟩ := hε_ev1
  -- Step 4: pick k so that δ = 1 / (4 * (k + 1)) ≤ η
  let k : ℕ := Nat.ceil (1 / (4 * η))
  set δ : ℝ := 1 / (4 * ((k : ℝ) + 1))
  have hδ_le : δ ≤ η := by
    have hk : 1 / (4 * η) ≤ (k : ℝ) := Nat.le_ceil _
    have h1 : 1 ≤ (k : ℝ) * (4 * η) := (div_le_iff₀ (by positivity)).mp hk
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  -- Step 5: refute IsAsymptoticAddBasisOfOrder 2
  intro hbasis
  unfold Set.IsAsymptoticAddBasisOfOrder at hbasis
  rw [Filter.eventually_cofinite] at hbasis
  -- A finite set of naturals is bounded above
  obtain ⟨B, hB⟩ := hbasis.bddAbove
  set M₀ : ℕ := max (N₀ + N₁) (B + 1)
  have hmem := hα_good k M₀
  unfold goodApproxSet at hmem
  simp only [Set.mem_iUnion] at hmem
  rcases hmem with ⟨m, hm_ge, hm_odd, p, hp_odd, hm_int⟩
  have hm_ge1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge1
  unfold approxInterval at hm_int
  rw [Set.mem_Ioo] at hm_int
  have happrox : |2 * (m : ℝ) * α - (p : ℝ)| < δ / (2 * (m : ℝ)) := by
    have habs : |α - (p : ℝ) / (2 * (m : ℝ))| < δ / (4 * (m : ℝ) ^ 2) :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    have hmul : |(2 * (m : ℝ)) * (α - (p : ℝ) / (2 * (m : ℝ)))| <
        (2 * (m : ℝ)) * (δ / (4 * (m : ℝ) ^ 2)) := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_lt_mul_of_pos_left habs (by positivity)
    have hlhs : (2 * (m : ℝ)) * (α - (p : ℝ) / (2 * (m : ℝ))) = 2 * (m : ℝ) * α - (p : ℝ) := by
      field_simp
    have hrhs : (2 * (m : ℝ)) * (δ / (4 * (m : ℝ) ^ 2)) = δ / (2 * (m : ℝ)) := by
      field_simp; ring
    rwa [hlhs, hrhs] at hmul
  have hnot_mem : m ∉ (2 : ℕ) • recurrenceSet α ε :=
    not_mem_two_nsmul_of_approx hη_pos hη_le hδ_le hε0 hε1 hsmall
      (le_trans (le_max_left _ _) hm_ge) hm_odd hp_odd happrox
  have hm_le_B : m ≤ B := hB hnot_mem
  have hm_gt_B : B + 1 ≤ m := le_trans (le_max_right _ _) hm_ge
  omega

end Erdos1147
