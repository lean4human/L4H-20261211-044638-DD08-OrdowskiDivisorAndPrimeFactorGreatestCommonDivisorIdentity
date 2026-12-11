import Target

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  let g := n.primeFactors.gcd (fun p => p - 1)
  apply Nat.dvd_antisymm
  · apply Finset.dvd_gcd
    intro p hp
    exact Finset.gcd_dvd (Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp, hn0⟩)
  · apply Finset.dvd_gcd
    intro d hd
    -- Robert Israel's argument uses closure of the residue 1 under multiplication.
    have congruent : ∀ a : ℕ, a ∣ n → 1 ≡ a [MOD g] := by
      apply Nat.recOnMul
      · simp [hn0]
      · intro _
        rfl
      · intro p hp hpn
        exact Nat.modEq_of_dvd' hp.one_lt.le (Finset.gcd_dvd (hp.mem_primeFactors hpn hn0))
      · intro a b ha hb hab
        have hac := ha ((dvd_mul_right a b).trans hab)
        have hbc := hb ((dvd_mul_left b a).trans hab)
        simpa only [one_mul] using hac.mul hbc
    exact (Nat.modEq_iff_dvd' (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd)
      (by omega))).mp (congruent d (Nat.dvd_of_mem_divisors hd))
