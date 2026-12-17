import Target
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

private def det30 (v w : P30) : ℝ := v.1*w.2 - v.2*w.1

private def side30 (p q r : P30) : ℝ := det30 (q-p) (r-p)

private theorem side_reverse30 (p q r : P30) : side30 q p r = -side30 p q r := by
  simp [side30,det30]
  ring

private theorem side_swap30 (p q r : P30) : side30 p q r = -side30 p r q := by
  simp [side30,det30]
  ring

private theorem side_affine30 (p q x y : P30) (t : ℝ) :
    side30 p q ((1-t) • x + t • y) = (1-t)*side30 p q x + t*side30 p q y := by
  simp [side30,det30,Prod.smul_fst,Prod.smul_snd]
  ring

private theorem det_eq_zero_imp30 {v w : P30} (hw : w ≠ 0) (h : det30 v w = 0) :
    ∃ s : ℝ, v = s • w := by
  by_cases h1 : w.1 = 0
  · have h2 : w.2 ≠ 0 := by
      intro z
      exact hw (Prod.ext h1 z)
    have v1 : v.1 = 0 := by
      unfold det30 at h
      rw [h1, mul_zero, sub_zero] at h
      exact (mul_eq_zero.mp h).resolve_right h2
    refine ⟨v.2/w.2, Prod.ext ?_ ?_⟩
    · simp [v1,h1,Prod.smul_fst]
    · simp only [Prod.smul_snd, smul_eq_mul]
      field_simp
  · refine ⟨v.1/w.1, Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst, smul_eq_mul]
      field_simp
    · simp only [Prod.smul_snd, smul_eq_mul]
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff h1).2
      unfold det30 at h
      linarith

private theorem affine_deriv30 {c : ℝ → P30} (x y : P30) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hDiff : DifferentiableAt ℝ c t)
    (hEq : ∀ u ∈ Set.Icc (0:ℝ) 1, c u = (1-u) • x + u • y) :
    deriv c t = y-x := by
  have hline : HasDerivAt (fun u : ℝ => (1-u) • x + u • y) (y-x) t := by
    have h1 : HasDerivAt (fun u : ℝ => 1-u) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1:ℝ)
    have h2 : HasDerivAt (fun u : ℝ => (1-u) • x + u • y)
        ((-1:ℝ) • x + (1:ℝ) • y) t := (h1.smul_const x).add ((hasDerivAt_id t).smul_const y)
    simpa only [neg_smul,one_smul,neg_add_eq_sub] using h2
  have hunique : UniqueDiffWithinAt ℝ (Set.Icc (0:ℝ) 1) t :=
    (uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1)) t ht
  exact (hDiff.hasDerivAt.hasDerivWithinAt.derivWithin hunique).symm.trans
    ((hline.hasDerivWithinAt.congr_of_mem hEq ht).derivWithin hunique)

private def incident30 {n m : ℕ} (a b : Fin m → Fin n)
    (i : Fin m) (v z : Fin n) : Prop :=
  (a i = v ∧ b i = z) ∨ (a i = z ∧ b i = v)

private def left30 {n m : ℕ} (p : Fin n → P30) (a b : Fin m → Fin n)
    (v w : Fin n) : Prop :=
  ∃ k : Fin m, ∃ z : Fin n, incident30 a b k v z ∧ 0 < side30 (p v) (p w) (p z)

private theorem side_anchor30 (p q : P30) : side30 p q p = 0 := by
  simp [side30,det30]

private theorem anchor_side30 {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n}
    {c : Fin m → ℝ → P30} {i : Fin m} {v w z : Fin n}
    (inc : incident30 a b i v z) (pos : 0 < side30 (p v) (p w) (p z))
    (linear : ∀ t ∈ Set.Icc (0:ℝ) 1, c i t = (1-t) • p (a i) + t • p (b i))
    (ends : c i 0 = p (a i) ∧ c i 1 = p (b i)) :
    ∀ t ∈ Set.Icc (0:ℝ) 1,
      0 ≤ side30 (p v) (p w) (c i t) ∧
      (side30 (p v) (p w) (c i t)=0 → c i t = p v) := by
  intro t ht
  have hside := (side_affine30 (p v) (p w) (p (a i)) (p (b i)) t)
  rw [← linear t ht] at hside
  rcases inc with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [h₁,h₂,side_anchor30,mul_zero,zero_add] at hside
    refine ⟨hside.symm ▸ mul_nonneg ht.1 pos.le,?_⟩
    intro h
    rw [hside] at h
    have ht0 := (mul_eq_zero.mp h).resolve_right pos.ne'
    rw [ht0,ends.1,h₁]
  · rw [h₁,h₂,side_anchor30,mul_zero,add_zero] at hside
    refine ⟨hside.symm ▸ mul_nonneg (sub_nonneg.mpr ht.2) pos.le,?_⟩
    intro h
    rw [hside] at h
    have ht1 := (mul_eq_zero.mp h).resolve_right pos.ne'
    rw [show t=1 by linarith,ends.2,h₂]

private theorem incident_param30 {n m : ℕ} {p : Fin n → P30}
    {a b : Fin m → Fin n} {c : Fin m → ℝ → P30} {i : Fin m} {v z : Fin n}
    (inc : incident30 a b i v z) (ends : c i 0 = p (a i) ∧ c i 1 = p (b i)) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, ∃ sign : ℝ, sign ≠ 0 ∧ c i t = p v ∧
      p z - p v = sign • (p (b i) - p (a i)) := by
  rcases inc with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨0,by norm_num,1,by norm_num,by simpa [h₁] using ends.1,by simp [h₁,h₂]⟩
  · exact ⟨1,by norm_num,-1,by norm_num,by simpa [h₂] using ends.2,by simp [h₁,h₂]⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro n m p a b c draw linear
  classical
  obtain ⟨pInj,ordered,_,arcs,meet⟩ := draw
  have ends (i : Fin m) : c i 0 = p (a i) ∧ c i 1 = p (b i) :=
    ⟨(arcs i).1,(arcs i).2.1⟩
  have derivatives (i : Fin m) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      deriv (c i) t = p (b i) - p (a i) := by
    apply affine_deriv30 _ _ ht _ (linear i)
    exact ((arcs i).2.2.1.differentiable (by simp)).differentiableAt
  have noBoth (i : Fin m) : ¬ (left30 p a b (a i) (b i) ∧ left30 p a b (b i) (a i)) := by
    rintro ⟨⟨k,z,hkinc,hkpos⟩,⟨l,w,hlinc,hlpos⟩⟩
    have kSide := anchor_side30 hkinc hkpos (linear k) (ends k)
    have lSide := anchor_side30 hlinc hlpos (linear l) (ends l)
    have endpointsNe : p (a i) ≠ p (b i) := fun h => (ne_of_lt (ordered i)) (pInj h)
    have kl : k ≠ l := by
      rintro rfl
      obtain ⟨t,ht,_,_,hv,_⟩ := incident_param30 hlinc (ends k)
      exact endpointsNe (((kSide t ht).2 (by rw [hv]; simp [side30,det30]; ring)).symm.trans hv)
    obtain ⟨z,hz,_⟩ := (meet k l kl).1
    obtain ⟨ht,hu,he⟩ := hz
    have K := kSide z.1 ht
    have L := lSide z.2 hu
    have h0 : side30 (p (a i)) (p (b i)) (c k z.1) = 0 := by
      have hl := L.1
      rw [side_reverse30,← he] at hl
      have hk := K.1
      linarith
    have h1 : side30 (p (b i)) (p (a i)) (c l z.2) = 0 := by
      rw [side_reverse30,← he,h0,neg_zero]
    exact endpointsNe ((K.2 h0).symm.trans (he.trans (L.2 h1)))
  have distinctDirections {i j : Fin m} {v w z : Fin n} (hij : i ≠ j)
      (iv : incident30 a b i v w) (jv : incident30 a b j v z) :
      side30 (p v) (p w) (p z) ≠ 0 := by
    intro zero
    obtain ⟨t,ht,si,hsi,hv,hi⟩ := incident_param30 iv (ends i)
    obtain ⟨u,hu,sj,hsj,hw,hj⟩ := incident_param30 jv (ends j)
    have nz : p z - p v ≠ 0 := by
      rw [hj,← derivatives j u hu]
      exact smul_ne_zero hsj ((arcs j).2.2.2.2.1 u hu)
    obtain ⟨r,hr⟩ := det_eq_zero_imp30 nz zero
    rw [hi,hj,← smul_assoc] at hr
    have hr' : p (b i) - p (a i) = (si⁻¹*(r*sj)) • (p (b j) - p (a j)) := by
      have hh := congrArg (fun x : P30 => si⁻¹ • x) hr
      simpa [smul_smul,hsi] using hh
    apply (meet i j hij).2 t ht u hu (hv.trans hw.symm) (si⁻¹*(r*sj))
    rw [derivatives i t ht,derivatives j u hu]
    exact hr'
  let charge (i : Fin m) : Fin n :=
    if left30 p a b (a i) (b i) then b i else a i
  have charged (i : Fin m) :
      ∃ z, incident30 a b i (charge i) z ∧ ¬ left30 p a b (charge i) z := by
    by_cases h : left30 p a b (a i) (b i)
    · simp only [charge,ite_eq_left h]
      exact ⟨a i,Or.inr ⟨rfl,rfl⟩,fun g => noBoth i ⟨h,g⟩⟩
    · simp only [charge,ite_eq_right h]
      exact ⟨b i,Or.inl ⟨rfl,rfl⟩,h⟩
  have chargeInj : Function.Injective charge := by
    intro i j eq
    by_contra! ne
    obtain ⟨w,iw,hi⟩ := charged i
    obtain ⟨z,jz,hj⟩ := charged j
    rw [← eq] at jz hj
    rcases lt_or_gt_of_ne (distinctDirections ne iw jz) with h | h
    · apply hj
      exact ⟨i,w,iw,by rw [side_swap30]; linarith⟩
    · exact hi ⟨j,z,jz,h⟩
  simpa using Fintype.card_le_of_injective charge chargeInj
