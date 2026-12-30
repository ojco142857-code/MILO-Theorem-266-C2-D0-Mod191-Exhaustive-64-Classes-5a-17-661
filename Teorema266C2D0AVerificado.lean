import Teorema266C2D0A

namespace MILO.Teorema266Verificado

open MILO.CierreFamilia_5a_17_661.Bloque3

/-!
# Teorema #266 de MILO — Verificación ampliada con cuatro motores estructurales y Teorema Maestro

Construcción certificada sobre `Teorema266C2D0A`:
- **Motor 1 (`motor1_normas_unitarias_y_semiperiodo_8_mod191_266`):** verificación exacta de que
  `h5_191 = (15, 106)`, `h17_191 = (179, 95)` y `hr_191 = (48, 84)` pertenecen al círculo unitario
  de `F₁₉₁[i]` (`x² + y² = 1`) y que `h5_191` tiene semiperíodo exacto `T = 8` (`h5^4 = (0, -1)`,
  `h5^8 = (-1, 0)`, `h5^16 = (1, 0)`).
- **Motor 2 (`motor2_exclusion_64_clases_d0_y_puente_compatible191_266`):** puente desde `c2_d0_a`
  hacia el predicado original sin deduplicar `compatible191`: para todos `a, k : Fin 8`,
  `compatible191 0 a.val k.val = false` (exclusión exhaustiva de las `64/64` clases de `d = 0`).
- **Motor 3 (`motor3_correccion_deduplicacion_y_cardinal_72_266`):** invarianza exacta de
  `geomOK` bajo `dedupList`, cardinal `patterns0.length = 72` y máscara `supportMasks[0]? = some (1, 2)`.
- **Motor 4 (`motor4_no_trivialidad_y_contraste_d2_266`):** contraste de no trivialidad con la
  distribución `d = 2` (`(1, 6)`), donde las tres clases `(0, 0), (0, 1), (0, 7)` cumplen
  `compatible191 2 a k = true` frente a `false` en `d = 0`.
-/

/-- **Motor 1**: Normas unitarias en `F₁₉₁[i]` y semiperíodo exacto `T = 8` de `h5_191`. -/
theorem motor1_normas_unitarias_y_semiperiodo_8_mod191_266 :
    (h5_191.1 ^ 2 + h5_191.2 ^ 2 = (1 : ZMod 191)) ∧
    (h17_191.1 ^ 2 + h17_191.2 ^ 2 = (1 : ZMod 191)) ∧
    (hr_191.1 ^ 2 + hr_191.2 ^ 2 = (1 : ZMod 191)) ∧
    (gp h5_191 4 = (0, -1)) ∧
    (gp h5_191 8 = (-1, 0)) ∧
    (gp h5_191 16 = (1, 0)) := by
  decide

private lemma mem_range8_266 (k : Fin 8) : k.val ∈ ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat) := by
  match k with
  | ⟨0, _⟩ => simp
  | ⟨1, _⟩ => simp
  | ⟨2, _⟩ => simp
  | ⟨3, _⟩ => simp
  | ⟨4, _⟩ => simp
  | ⟨5, _⟩ => simp
  | ⟨6, _⟩ => simp
  | ⟨7, _⟩ => simp

/-- **Motor 2**: Exclusión exhaustiva de las `64/64` clases `(a, k) ∈ Fin 8 × Fin 8` de `d = 0`
    para el predicado original `compatible191`. -/
theorem motor2_exclusion_64_clases_d0_y_puente_compatible191_266 :
    ∀ a k : Fin 8, compatible191 0 a.val k.val = false := by
  intro a k
  rw [← compatible191Fast_eq]
  have hrow : c2RowOK 0 a.val = true := c2_d0_a a
  unfold c2RowOK at hrow
  have hall := List.all_eq_true.mp hrow k.val (mem_range8_266 k)
  have heq : compatible191Fast 0 a.val k.val = allowed191 0 a.val k.val := beq_iff_eq.mp hall
  rw [heq]
  rfl

/-- **Motor 3**: Invarianza formal de `geomOK` bajo `dedupList`, cardinal `72` de `patterns0`
    y verificación de la máscara `(1, 2)` en `d = 0`. -/
theorem motor3_correccion_deduplicacion_y_cardinal_72_266 :
    (∀ (vs : List (List (ZMod 191))) (pats : List Pat),
      geomOK (vs.map dedupList) pats = geomOK vs pats) ∧
    (patterns0.length = 72) ∧
    (supportMasks[0]? = some (1, 2)) := by
  refine ⟨fun vs pats => geomOK_dedup vs pats, by decide, by decide⟩

/-- **Motor 4**: No trivialidad del filtro `compatible191`: las tres clases `(0, 0)`, `(0, 1)`,
    `(0, 7)` sobreviven en `d = 2` (`true`), contrastando con `d = 0` (`false`). -/
theorem motor4_no_trivialidad_y_contraste_d2_266 :
    (compatible191Fast 2 0 0 = true ∧ compatible191Fast 2 0 1 = true ∧ compatible191Fast 2 0 7 = true) ∧
    (compatible191 0 0 0 = false ∧ compatible191 0 0 1 = false ∧ compatible191 0 0 7 = false) := by
  refine ⟨by decide, ?_⟩
  exact ⟨motor2_exclusion_64_clases_d0_y_puente_compatible191_266 ⟨0, by decide⟩ ⟨0, by decide⟩,
         motor2_exclusion_64_clases_d0_y_puente_compatible191_266 ⟨0, by decide⟩ ⟨1, by decide⟩,
         motor2_exclusion_64_clases_d0_y_puente_compatible191_266 ⟨0, by decide⟩ ⟨7, by decide⟩⟩

/-- **Teorema Maestro #266**: Conjunción certificada del Teorema #266 (`c2_d0_a`) y sus cuatro
    motores estructurales en Lean 4.36.0 + Mathlib. -/
theorem teorema_maestro_266 :
    (∀ a : Fin 8, c2RowOK 0 a.val = true) ∧
    (∀ a k : Fin 8, compatible191 0 a.val k.val = false) ∧
    (gp h5_191 8 = (-1, 0) ∧ gp h5_191 16 = (1, 0)) ∧
    (patterns0.length = 72 ∧ compatible191Fast 2 0 0 = true) := by
  exact ⟨c2_d0_a,
         motor2_exclusion_64_clases_d0_y_puente_compatible191_266,
         ⟨motor1_normas_unitarias_y_semiperiodo_8_mod191_266.2.2.2.2.1,
          motor1_normas_unitarias_y_semiperiodo_8_mod191_266.2.2.2.2.2⟩,
         ⟨motor3_correccion_deduplicacion_y_cardinal_72_266.2.1,
          motor4_no_trivialidad_y_contraste_d2_266.1.1⟩⟩

#print axioms motor1_normas_unitarias_y_semiperiodo_8_mod191_266
#print axioms motor2_exclusion_64_clases_d0_y_puente_compatible191_266
#print axioms motor3_correccion_deduplicacion_y_cardinal_72_266
#print axioms motor4_no_trivialidad_y_contraste_d2_266
#print axioms teorema_maestro_266

end MILO.Teorema266Verificado
