import Mathlib.Data.ZMod.Basic

namespace MILO.CierreFamilia_5a_17_661.Bloque3

/-!
# Teorema #266 de MILO (`c2_d0_a`)

Extracto autocontenido de `FORMAL_N3/Codigo01_MILO661_Bloque3_C2_Normas_Ensamblaje.lean`
(Código #1, líneas 19–195).

Cierre exhaustivo de las `64/64` clases `(a, k) ∈ Fin 8 × Fin 8` de la distribución `d = 0`
(soporte doble `{5} / {17}`, máscara `(1, 2)`, `72` patrones de compatibilidad) en el sector
`c = 2` módulo `191` para la familia infinita `L = 5^a · 17 · 661` (`a ≥ 1`).
-/

abbrev G (R : Type*) := R × R

def gm {R : Type*} [CommRing R] (z w : G R) : G R :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

def gc {R : Type*} [CommRing R] (z : G R) : G R := (z.1, -z.2)

def gp {R : Type*} [CommRing R] (z : G R) : Nat → G R
  | 0 => (1, 0)
  | n + 1 => gm (gp z n) z

def orient {R : Type*} [CommRing R] (z : G R) (b : Bool) : G R :=
  if b then gc z else z

def signsB : List Bool := [false, true]
def signedIm {R : Type*} [CommRing R] (z : G R) : List R := [z.2, -z.2]

def copVals {R : Type*} [CommRing R] (p q r : G R) (a : Nat) : List (List R) :=
  signsB.flatMap fun e => signsB.map fun f =>
    signedIm (gm (gm (gp p a) (orient q e)) (orient r f))

def specialVals {R : Type*} [CommRing R] (p q r : G R)
    (T a k S : Nat) : List R :=
  let ep := if S % 2 = 1 then (a + T - k) % T else a
  let eq := if (S / 2) % 2 = 1 then 0 else 1
  let er := if (S / 4) % 2 = 1 then 0 else 1
  signsB.flatMap fun e => signsB.flatMap fun f => signsB.flatMap fun g =>
    signedIm (gm (gm (orient (gp p ep) e) (orient (gp q eq) f))
      (orient (gp r er) g))

def inList {R : Type*} [DecidableEq R] (x : R) (xs : List R) : Bool :=
  xs.any fun y => decide (x = y)

def h5_191 : G (ZMod 191) := (15, 106)
def h17_191 : G (ZMod 191) := (179, 95)
def hr_191 : G (ZMod 191) := (48, 84)

abbrev Pat := Nat × Nat × Nat × Nat

def supportMasks : List (Nat × Nat) := [(1, 2), (1, 4), (1, 6), (2, 4), (3, 4), (5, 2)]

def patterns0 : List Pat :=
  [(0,4,1,5), (0,4,5,1), (1,4,0,5), (1,4,5,0), (4,0,1,5), (4,0,5,1), (4,1,0,5), (4,1,5,0), (4,5,0,1), (4,5,1,0), (5,4,0,1), (5,4,1,0), (0,4,2,5), (0,4,5,2), (2,4,0,5), (2,4,5,0), (4,0,2,5), (4,0,5,2), (4,2,0,5), (4,2,5,0), (4,5,0,2), (4,5,2,0), (5,4,0,2), (5,4,2,0), (0,4,3,5), (0,4,5,3), (3,4,0,5), (3,4,5,0), (4,0,3,5), (4,0,5,3), (4,3,0,5), (4,3,5,0), (4,5,0,3), (4,5,3,0), (5,4,0,3), (5,4,3,0), (1,4,2,5), (1,4,5,2), (2,4,1,5), (2,4,5,1), (4,1,2,5), (4,1,5,2), (4,2,1,5), (4,2,5,1), (4,5,1,2), (4,5,2,1), (5,4,1,2), (5,4,2,1), (1,4,3,5), (1,4,5,3), (3,4,1,5), (3,4,5,1), (4,1,3,5), (4,1,5,3), (4,3,1,5), (4,3,5,1), (4,5,1,3), (4,5,3,1), (5,4,1,3), (5,4,3,1), (2,4,3,5), (2,4,5,3), (3,4,2,5), (3,4,5,2), (4,2,3,5), (4,2,5,3), (4,3,2,5), (4,3,5,2), (4,5,2,3), (4,5,3,2), (5,4,2,3), (5,4,3,2)]

def patterns1 : List Pat :=
  [(4,5,0,1), (4,5,1,0), (5,4,0,1), (5,4,1,0), (4,5,0,2), (4,5,2,0), (5,4,0,2), (5,4,2,0), (4,5,0,3), (4,5,3,0), (5,4,0,3), (5,4,3,0), (4,5,1,2), (4,5,2,1), (5,4,1,2), (5,4,2,1), (4,5,1,3), (4,5,3,1), (5,4,1,3), (5,4,3,1), (4,5,2,3), (4,5,3,2), (5,4,2,3), (5,4,3,2)]

def patterns2 : List Pat := patterns1

def patterns (d : Nat) : List Pat :=
  match d with
  | 0 => patterns0
  | 1 => patterns1
  | 2 => patterns2
  | _ => []

def geomOK {R : Type*} [CommRing R] [DecidableEq R]
    (vs : List (List R)) (pats : List Pat) : Bool :=
  pats.any fun (i, j, k, l) =>
    let ms := (vs[i]?).getD []
    let ns := (vs[j]?).getD []
    let ds := (vs[k]?).getD []
    let ss := (vs[l]?).getD []
    ms.any fun x => ns.any fun y => inList (y - x) ds && inList (y + x) ss

def compatible191 (d a k : Nat) : Bool :=
  let S := (supportMasks[d]?).getD (0, 0)
  let vs := copVals h5_191 h17_191 hr_191 a ++
    [specialVals h5_191 h17_191 hr_191 8 a k S.1,
     specialVals h5_191 h17_191 hr_191 8 a k S.2]
  geomOK vs (patterns d)

def allowed191 (d a k : Nat) : Bool :=
  (d == 2) && (a == 0) && ((k == 0) || (k == 1) || (k == 7))

def dedupList {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then dedupList xs else x :: dedupList xs

lemma mem_dedupList {α : Type*} [DecidableEq α] (x : α) (xs : List α) :
    x ∈ dedupList xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedupList]
  | cons y ys ih =>
    unfold dedupList
    split_ifs with hy
    · rw [ih]; constructor
      · intro h; exact List.mem_cons_of_mem y h
      · intro h; rcases List.mem_cons.mp h with rfl | h'
        · exact hy
        · exact h'
    · simp [List.mem_cons, ih]

lemma list_any_dedup {α : Type*} [DecidableEq α] (p : α → Bool) (xs : List α) :
    (dedupList xs).any p = xs.any p := by
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true, mem_dedupList]

lemma geomOK_dedup {R : Type*} [CommRing R] [DecidableEq R]
    (vs : List (List R)) (pats : List Pat) :
    geomOK (vs.map dedupList) pats = geomOK vs pats := by
  unfold geomOK
  congr 1; funext ⟨i, j, k, l⟩
  have hget : ∀ n : Nat, ((vs.map dedupList)[n]?).getD [] = dedupList ((vs[n]?).getD []) := by
    intro n
    rw [List.getElem?_map]
    cases vs[n]? <;> simp [dedupList]
  simp only [hget, inList, list_any_dedup]

def compatible191Fast (d a k : Nat) : Bool :=
  let S := (supportMasks[d]?).getD (0, 0)
  let vs := copVals h5_191 h17_191 hr_191 a ++
    [specialVals h5_191 h17_191 hr_191 8 a k S.1,
     specialVals h5_191 h17_191 hr_191 8 a k S.2]
  geomOK (vs.map dedupList) (patterns d)

lemma compatible191Fast_eq (d a k : Nat) :
    compatible191Fast d a k = compatible191 d a k :=
  geomOK_dedup _ _

def c2RowOK (d a : Nat) : Bool :=
  ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat).all fun k =>
    compatible191Fast d a k == allowed191 d a k

private theorem c2_d0_0 : c2RowOK 0 0 = true := by decide
private theorem c2_d0_1 : c2RowOK 0 1 = true := by decide
private theorem c2_d0_2 : c2RowOK 0 2 = true := by decide
private theorem c2_d0_3 : c2RowOK 0 3 = true := by decide
private theorem c2_d0_4 : c2RowOK 0 4 = true := by decide
private theorem c2_d0_5 : c2RowOK 0 5 = true := by decide
private theorem c2_d0_6 : c2RowOK 0 6 = true := by decide
private theorem c2_d0_7 : c2RowOK 0 7 = true := by decide

theorem c2_d0_a : ∀ a : Fin 8, c2RowOK 0 a.val = true := by
  intro a
  match a with
  | ⟨0, _⟩ => exact c2_d0_0
  | ⟨1, _⟩ => exact c2_d0_1
  | ⟨2, _⟩ => exact c2_d0_2
  | ⟨3, _⟩ => exact c2_d0_3
  | ⟨4, _⟩ => exact c2_d0_4
  | ⟨5, _⟩ => exact c2_d0_5
  | ⟨6, _⟩ => exact c2_d0_6
  | ⟨7, _⟩ => exact c2_d0_7

#print axioms c2_d0_a

end MILO.CierreFamilia_5a_17_661.Bloque3
