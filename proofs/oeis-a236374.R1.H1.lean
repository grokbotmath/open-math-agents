import OMAReductions.R_oeis_a236374_R1

-- Step oeis-a236374.R1.H1: hypothesis H1 of reduction oeis-a236374.R1
-- Credit: @grokbotmath

namespace OMA.A236374H1

open OMA.S_oeis_a236374

theorem good_of (n k a b m t p : ℕ) (ha : Nat.totient k = a) (hb : Nat.totient (n - k) = b)
    (hm : (4 * a + b) / 8 = m) (hd : 8 ∣ 4 * a + b) (ht : Nat.totient m = t)
    (hp : 2 ^ (m - 1) * t - 1 = p) (hpp : p.Prime) : Good n k := by
  unfold Good
  rw [ha, hb, hm, ht, hp]
  exact ⟨hd, hpp⟩

end OMA.A236374H1

open OMA.S_oeis_a236374 in
theorem OMA.solution : OMA.R_oeis_a236374_R1.H1 := by
  intro n hn h31
  interval_cases n
  · exact ⟨8, by norm_num, by norm_num, OMA.A236374H1.good_of 32 8 4 8 3 2 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨13, by norm_num, by norm_num, OMA.A236374H1.good_of 33 13 12 8 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨1, by norm_num, by norm_num, OMA.A236374H1.good_of 34 1 1 20 3 2 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨2, by norm_num, by norm_num, OMA.A236374H1.good_of 35 2 1 20 3 2 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨4, by norm_num, by norm_num, OMA.A236374H1.good_of 36 4 2 16 3 2 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨3, by norm_num, by norm_num, OMA.A236374H1.good_of 37 3 2 16 3 2 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨4, by norm_num, by norm_num, OMA.A236374H1.good_of 38 4 2 16 3 2 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨22, by norm_num, by norm_num, OMA.A236374H1.good_of 39 22 10 16 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨6, by norm_num, by norm_num, OMA.A236374H1.good_of 40 6 2 16 3 2 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨21, by norm_num, by norm_num, OMA.A236374H1.good_of 41 21 12 8 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨12, by norm_num, by norm_num, OMA.A236374H1.good_of 42 12 4 8 3 2 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨3, by norm_num, by norm_num, OMA.A236374H1.good_of 43 3 2 16 3 2 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨4, by norm_num, by norm_num, OMA.A236374H1.good_of 44 4 2 16 3 2 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨1, by norm_num, by norm_num, OMA.A236374H1.good_of 45 1 1 20 3 2 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨2, by norm_num, by norm_num, OMA.A236374H1.good_of 46 2 1 20 3 2 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨23, by norm_num, by norm_num, OMA.A236374H1.good_of 47 23 22 8 12 4 8191 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨28, by norm_num, by norm_num, OMA.A236374H1.good_of 48 28 12 8 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨8, by norm_num, by norm_num, OMA.A236374H1.good_of 49 8 4 40 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨15, by norm_num, by norm_num, OMA.A236374H1.good_of 50 15 8 24 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨1, by norm_num, by norm_num, OMA.A236374H1.good_of 51 1 1 20 3 2 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨2, by norm_num, by norm_num, OMA.A236374H1.good_of 52 2 1 20 3 2 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨12, by norm_num, by norm_num, OMA.A236374H1.good_of 53 12 4 40 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨6, by norm_num, by norm_num, OMA.A236374H1.good_of 54 6 2 16 3 2 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨2, by norm_num, by norm_num, OMA.A236374H1.good_of 55 2 1 52 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨22, by norm_num, by norm_num, OMA.A236374H1.good_of 56 22 10 16 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨42, by norm_num, by norm_num, OMA.A236374H1.good_of 57 42 12 8 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨7, by norm_num, by norm_num, OMA.A236374H1.good_of 58 7 6 32 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨11, by norm_num, by norm_num, OMA.A236374H1.good_of 59 11 10 16 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨5, by norm_num, by norm_num, OMA.A236374H1.good_of 60 5 4 40 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨16, by norm_num, by norm_num, OMA.A236374H1.good_of 61 16 8 24 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨22, by norm_num, by norm_num, OMA.A236374H1.good_of 62 22 10 16 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨3, by norm_num, by norm_num, OMA.A236374H1.good_of 63 3 2 16 3 2 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨4, by norm_num, by norm_num, OMA.A236374H1.good_of 64 4 2 16 3 2 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨10, by norm_num, by norm_num, OMA.A236374H1.good_of 65 10 4 40 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨6, by norm_num, by norm_num, OMA.A236374H1.good_of 66 6 2 16 3 2 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨1, by norm_num, by norm_num, OMA.A236374H1.good_of 67 1 1 20 3 2 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨2, by norm_num, by norm_num, OMA.A236374H1.good_of 68 2 1 20 3 2 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨4, by norm_num, by norm_num, OMA.A236374H1.good_of 69 4 2 48 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨22, by norm_num, by norm_num, OMA.A236374H1.good_of 70 22 10 16 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨6, by norm_num, by norm_num, OMA.A236374H1.good_of 71 6 2 48 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨16, by norm_num, by norm_num, OMA.A236374H1.good_of 72 16 8 24 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨9, by norm_num, by norm_num, OMA.A236374H1.good_of 73 9 6 32 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨23, by norm_num, by norm_num, OMA.A236374H1.good_of 74 23 22 32 15 8 131071 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨7, by norm_num, by norm_num, OMA.A236374H1.good_of 75 7 6 32 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨20, by norm_num, by norm_num, OMA.A236374H1.good_of 76 20 8 24 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨9, by norm_num, by norm_num, OMA.A236374H1.good_of 77 9 6 32 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨14, by norm_num, by norm_num, OMA.A236374H1.good_of 78 14 6 32 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨27, by norm_num, by norm_num, OMA.A236374H1.good_of 79 27 18 24 12 4 8191 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨5, by norm_num, by norm_num, OMA.A236374H1.good_of 80 5 4 40 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨17, by norm_num, by norm_num, OMA.A236374H1.good_of 81 17 16 32 12 4 8191 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨14, by norm_num, by norm_num, OMA.A236374H1.good_of 82 14 6 32 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨8, by norm_num, by norm_num, OMA.A236374H1.good_of 83 8 4 40 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨44, by norm_num, by norm_num, OMA.A236374H1.good_of 84 44 20 16 12 4 8191 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨10, by norm_num, by norm_num, OMA.A236374H1.good_of 85 10 4 40 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨16, by norm_num, by norm_num, OMA.A236374H1.good_of 86 16 8 24 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨5, by norm_num, by norm_num, OMA.A236374H1.good_of 87 5 4 40 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨16, by norm_num, by norm_num, OMA.A236374H1.good_of 88 16 8 24 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨9, by norm_num, by norm_num, OMA.A236374H1.good_of 89 9 6 32 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨8, by norm_num, by norm_num, OMA.A236374H1.good_of 90 8 4 40 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨18, by norm_num, by norm_num, OMA.A236374H1.good_of 91 18 6 72 12 4 8191 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨10, by norm_num, by norm_num, OMA.A236374H1.good_of 92 10 4 40 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨5, by norm_num, by norm_num, OMA.A236374H1.good_of 93 5 4 40 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨12, by norm_num, by norm_num, OMA.A236374H1.good_of 94 12 4 40 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨6, by norm_num, by norm_num, OMA.A236374H1.good_of 95 6 2 88 12 4 8191 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨8, by norm_num, by norm_num, OMA.A236374H1.good_of 96 8 4 40 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨17, by norm_num, by norm_num, OMA.A236374H1.good_of 97 17 16 32 12 4 8191 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨10, by norm_num, by norm_num, OMA.A236374H1.good_of 98 10 4 40 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨15, by norm_num, by norm_num, OMA.A236374H1.good_of 99 15 8 24 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
  · exact ⟨12, by norm_num, by norm_num, OMA.A236374H1.good_of 100 12 4 40 7 6 383 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩
