import Std
set_option autoImplicit false
set_option maxHeartbeats 4000000
/- The local obstruction in Section 6, directly at arbitrary scale.
   The first edge may run in either direction. No base rank is fixed. -/
def Assigned (f : Nat → Int) (c : Int) : Prop :=
  (f 1 = f 0 + 17*c ∨ f 1 = f 0 - 17*c) ∧
  (f 2 = f 0 + 16*c ∨ f 2 = f 0 - 16*c) ∧
  (f 3 = f 0 + 15*c ∨ f 3 = f 0 - 15*c) ∧
  (f 4 = f 2 + 14*c ∨ f 4 = f 2 - 14*c) ∧
  (f 5 = f 2 + 13*c ∨ f 5 = f 2 - 13*c) ∧
  (f 6 = f 4 + 12*c ∨ f 6 = f 4 - 12*c) ∧
  (f 7 = f 3 + 11*c ∨ f 7 = f 3 - 11*c) ∧
  (f 8 = f 3 + 10*c ∨ f 8 = f 3 - 10*c) ∧
  (f 9 = f 5 + 9*c ∨ f 9 = f 5 - 9*c) ∧
  (f 10 = f 4 + 8*c ∨ f 10 = f 4 - 8*c) ∧
  (f 11 = f 6 + 7*c ∨ f 11 = f 6 - 7*c) ∧
  (f 12 = f 11 + 6*c ∨ f 12 = f 11 - 6*c) ∧
  (f 13 = f 12 + 5*c ∨ f 13 = f 12 - 5*c) ∧
  (f 14 = f 8 + 4*c ∨ f 14 = f 8 - 4*c) ∧
  (f 15 = f 13 + 3*c ∨ f 15 = f 13 - 3*c) ∧
  (f 16 = f 13 + 2*c ∨ f 16 = f 13 - 2*c) ∧
  (f 17 = f 9 + 1*c ∨ f 17 = f 9 - 1*c)

private theorem mirror {x y d : Int} (M : Int) (h : x = y+d ∨ x = y-d) :
    M-x = M-y+d ∨ M-x = M-y-d := by omega

theorem obstruction (f : Nat → Int) (c M : Int)
    (hc : 0 < c) (hM : M < 18*c)
    (box : ∀ i : Nat, i ≤ 17 → 0 ≤ f i ∧ f i ≤ M)
    (inj : ∀ i j : Nat, i < j → j ≤ 17 → f i ≠ f j)
    (assigned : Assigned f c) : False := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17⟩ := assigned
  have oriented : ∀ (g : Nat → Int),
      (∀ i : Nat, i ≤ 17 → 0 ≤ g i ∧ g i ≤ M) →
      (∀ i j : Nat, i < j → j ≤ 17 → g i ≠ g j) →
      Assigned g c → g 1 = g 0 + 17*c → False := by
    intro g bounds unique edges start
    clear box inj e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17⟩ := edges
    have low := bounds 0 (by decide)
    have high := bounds 1 (by decide)
    have b2 := bounds 2 (by decide)
    have v2 : g 2 = g 0 + 16*c := by
      clear d1 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17
      omega
    clear d2
    have b3 := bounds 3 (by decide)
    have v3 : g 3 = g 0 + 15*c := by
      clear d1 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17
      omega
    clear d3
    have b4 := bounds 4 (by decide)
    have v4 : g 4 = g 0 + 2*c := by
      clear d1 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17
      omega
    clear d4
    have b5 := bounds 5 (by decide)
    have v5 : g 5 = g 0 + 3*c := by
      clear d1 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17
      omega
    clear d5
    have b6 := bounds 6 (by decide)
    have v6 : g 6 = g 0 + 14*c := by
      clear d1 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17
      omega
    clear d6
    have b7 := bounds 7 (by decide)
    have v7 : g 7 = g 0 + 4*c := by
      clear d1 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17
      omega
    clear d7
    have b8 := bounds 8 (by decide)
    have v8 : g 8 = g 0 + 5*c := by
      clear d1 d9 d10 d11 d12 d13 d14 d15 d16 d17
      omega
    clear d8
    have b9 := bounds 9 (by decide)
    have v9 : g 9 = g 0 + 12*c := by
      clear d1 d10 d11 d12 d13 d14 d15 d16 d17
      omega
    clear d9
    have b10 := bounds 10 (by decide)
    have v10 : g 10 = g 0 + 10*c := by
      clear d1 d11 d12 d13 d14 d15 d16 d17
      omega
    clear d10
    have b11 := bounds 11 (by decide)
    have v11 : g 11 = g 0 + 7*c := by
      clear d1 d12 d13 d14 d15 d16 d17
      omega
    clear d11
    have b13 := bounds 13 (by decide)
    have b15 := bounds 15 (by decide)
    have u515 := unique 5 15 (by decide) (by decide)
    have u1214 := unique 12 14 (by decide) (by decide)
    have u1415 := unique 14 15 (by decide) (by decide)
    have u1517 := unique 15 17 (by decide) (by decide)
    have u1217 := unique 12 17 (by decide) (by decide)
    have u815 := unique 8 15 (by decide) (by decide)
    clear d16
    omega
  rcases e1 with pos | neg
  · exact oriented f box inj (by exact ⟨Or.inl pos,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17⟩) pos
  · apply oriented (fun i => M - f i)
    · intro i hi
      have := box i hi
      omega
    · intro i j hij hj
      have := inj i j hij hj
      omega
    · exact ⟨mirror M (Or.inr neg), mirror M e2,
        mirror M e3,
        mirror M e4,
        mirror M e5,
        mirror M e6,
        mirror M e7,
        mirror M e8,
        mirror M e9,
        mirror M e10,
        mirror M e11,
        mirror M e12,
        mirror M e13,
        mirror M e14,
        mirror M e15,
        mirror M e16,
        mirror M e17⟩
    · change M - f 1 = M - f 0 + 17*c
      clear e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17
      omega

theorem packed_scale (s i : Int) (hs : 1 ≤ s) (hi : 0 ≤ i) (lt : i < s) :
    17 * (104*(18*s)+3*i) + i < 32760*s ∧
    32760*s < 18 * (104*(18*s)+3*i) := by omega

#print axioms obstruction
#print axioms packed_scale

/- The two balanced rows of Section 6, checked by kernel reduction. -/
def parent : List Nat := [0,0,0,0,2,2,4,3,3,5,4,6,11,12,8,13,13,9]
def rowA : List Nat := [0,17,16,15,2,3,14,4,5,12,10,7,1,6,1,9,8,11]
def rowB : List Nat := [0,17,16,15,2,3,14,4,5,12,10,7,13,8,9,11,6,13]
def lengths (xs : List Nat) : List Nat :=
  (List.range 17).map fun i =>
    let a := xs[i+1]!
    let b := xs[parent[i+1]!]!
    (a-b)+(b-a)

set_option maxRecDepth 8192 in
theorem balanced :
    ((List.range 18).all fun i => (rowA ++ rowB).count i == 2) = true ∧
    lengths rowA = (List.range 17).map (fun i => 17-i) ∧
    lengths rowB = lengths rowA := by decide

#print axioms balanced
