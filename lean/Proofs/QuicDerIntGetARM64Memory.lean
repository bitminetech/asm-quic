import Proofs.QuicDerIntGetARM64Steps
import Proofs.QuicDerIntGetBaseline
import Std.Tactic.BVDecide

set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Quic.DerIntGet.ARM64

open Arm64
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Load)

private abbrev Word := BitVec 64

theorem storeOther (m : Memory) (p a : Address) (v : Word)
    (apart : ∀ i, i < 8 → a ≠ address p i) : (m.write64 p v).cells a = m.cells a := by
  have a0 : a ≠ p + 0#64 := apart 0 (by decide)
  have a1 : a ≠ p + 1#64 := apart 1 (by decide)
  have a2 : a ≠ p + 2#64 := apart 2 (by decide)
  have a3 : a ≠ p + 3#64 := apart 3 (by decide)
  have a4 : a ≠ p + 4#64 := apart 4 (by decide)
  have a5 : a ≠ p + 5#64 := apart 5 (by decide)
  have a6 : a ≠ p + 6#64 := apart 6 (by decide)
  have a7 : a ≠ p + 7#64 := apart 7 (by decide)
  simp only [Memory.write64, Memory.write8, if_neg a0, if_neg a1, if_neg a2,
    if_neg a3, if_neg a4, if_neg a5, if_neg a6, if_neg a7]

theorem permWrite8 (m : Memory) (p a : Address) (v : BitVec 8) :
    (m.write8 p v).perm a = m.perm a := by
  by_cases h : a = p
  · subst a
    cases e : m.cells p with
    | none => simp [Memory.perm, Memory.write8, Memory.rawPerm, e]
    | some cell =>
      obtain ⟨perms, byte⟩ := cell
      cases perms <;> simp [Memory.perm, Memory.write8, Memory.rawPerm, e, Perm.rwx]
  · simp [Memory.perm, Memory.write8, h]

theorem permWrite (m : Memory) (p a : Address) (v : Word) :
    (m.write64 p v).perm a = m.perm a := by simp only [Memory.write64, permWrite8]

theorem readByteWrite (m : Memory) (p a : Address) (v : BitVec 8) :
    (m.write8 p v).read8 a = if a = p then v else m.read8 a := by
  by_cases e : a = p <;> simp [Memory.read8, Memory.write8, e]

theorem cellByteWrite (m : Memory) (p a : Address) (v : BitVec 8) (h : a ≠ p) :
    (m.write8 p v).cells a = m.cells a := by simp [Memory.write8, h]

theorem readWordWrite (m : Memory) (p : Address) (v : Word) :
    (m.write64 p v).read64 p = v := by
  simp only [Memory.read64, Memory.write64, readByteWrite]
  have h (i j : BitVec 64) (h : i ≠ j) : p + i ≠ p + j := by
    intro e
    apply h
    bv_omega
  simp (config := {decide := true}) [h]
  bv_decide

theorem agreeRead32 (m t : Memory) (p : Address)
    (h : ∀ j < 4, t.cells (address p j) = m.cells (address p j)) :
    t.read32 p = m.read32 p := by
  have r (j : Nat) (hj : j < 4) : t.read8 (address p j) = m.read8 (address p j) := by
    simp only [Memory.read8, h j hj]
  simp only [Memory.read32, ← show address p 0 = p + 0#64 from rfl,
    ← show address p 1 = p + 1#64 from rfl, ← show address p 2 = p + 2#64 from rfl,
    ← show address p 3 = p + 3#64 from rfl,
    r 0 (by decide), r 1 (by decide), r 2 (by decide), r 3 (by decide)]

theorem image_of_agrees (m t : Memory) (base : Address) (img : HasImage base m)
    (perm : ∀ a, t.perm a = m.perm a)
    (cells : ∀ j < 256, t.cells (address base j) = m.cells (address base j)) :
    HasImage base t := by
  intro i
  obtain ⟨aligned, exec, word⟩ := img i
  refine ⟨aligned, ?_, ?_⟩
  · simpa [Memory.canExec, Memory.allPerm, perm] using exec
  · rw [← word]
    apply agreeRead32
    intro j hj
    rw [site, address_add]
    have hi : i.val < 64 := i.isLt
    exact cells _ (by omega)

def ByteFrame (allowed : Address → Prop) (m t : Memory) : Prop :=
  (∀ a, t.perm a = m.perm a) ∧ (∀ a, ¬ allowed a → t.cells a = m.cells a)

theorem ByteFrame.refl {allowed : Address → Prop} (m : Memory) : ByteFrame allowed m m :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem ByteFrame.trans {allowed : Address → Prop} {m t u : Memory}
    (mt : ByteFrame allowed m t) (tu : ByteFrame allowed t u) : ByteFrame allowed m u :=
  ⟨fun a => (tu.1 a).trans (mt.1 a), fun a h => (tu.2 a h).trans (mt.2 a h)⟩

theorem ByteFrame.byte {allowed : Address → Prop} {m : Memory} {p : Address} {v : BitVec 8}
    (h : allowed p) : ByteFrame allowed m (m.write8 p v) :=
  ⟨fun a => permWrite8 m p a v, fun _ ha => cellByteWrite _ _ _ _ (fun eq => ha (eq ▸ h))⟩

theorem ByteFrame.word {allowed : Address → Prop} {m : Memory} {p : Address} {v : Word}
    (h : ∀ i < 8, allowed (address p i)) : ByteFrame allowed m (m.write64 p v) :=
  ⟨fun a => permWrite m p a v,
    fun _ ha => storeOther _ _ _ _ (fun i hi eq => ha (eq ▸ h i hi))⟩

theorem ByteFrame.mono {P Q : Address → Prop} {m t : Memory}
    (hf : ByteFrame P m t) (sub : ∀ a, P a → Q a) : ByteFrame Q m t :=
  ⟨hf.1, fun a h => hf.2 a (fun q => h (sub a q))⟩

theorem ByteFrame.read8 {P : Address → Prop} {m t : Memory} {a : Address}
    (hf : ByteFrame P m t) (apart : ¬ P a) : t.read8 a = m.read8 a := by
  unfold Memory.read8
  rw [hf.2 _ apart]

theorem ByteFrame.read64 {P : Address → Prop} {m t : Memory} {a : Address}
    (hf : ByteFrame P m t) (apart : ∀ i < 8, ¬ P (address a i)) :
    t.read64 a = m.read64 a := by
  simp only [Memory.read64]
  have same (i : Nat) (hi : i < 8) : t.read8 (address a i) = m.read8 (address a i) :=
    hf.read8 (apart _ hi)
  simp only [← show address a 0 = a + 0#64 from rfl,
    ← show address a 1 = a + 1#64 from rfl, ← show address a 2 = a + 2#64 from rfl,
    ← show address a 3 = a + 3#64 from rfl, ← show address a 4 = a + 4#64 from rfl,
    ← show address a 5 = a + 5#64 from rfl, ← show address a 6 = a + 6#64 from rfl,
    ← show address a 7 = a + 7#64 from rfl,
    same 0 (by decide), same 1 (by decide), same 2 (by decide), same 3 (by decide),
    same 4 (by decide), same 5 (by decide), same 6 (by decide), same 7 (by decide)]

theorem ByteFrame.canRead {P : Address → Prop} {m t : Memory} {a : Address}
    (hf : ByteFrame P m t) (apart : ¬P a) :
    t.canRead a 1 = m.canRead a 1 := by
  simp [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, Memory.perm,
    Memory.isLazyFree, hf.2 _ apart]

theorem ByteFrame.canWrite {P : Address → Prop} {m t : Memory} {a : Address}
    (hf : ByteFrame P m t) (w : Nat) :
    t.canWrite a w = m.canWrite a w := by
  unfold Memory.canWrite
  induction w generalizing a with
  | zero => rfl
  | succ w ih => simp [Memory.allPerm, hf.1, ih]

def OutputRange (p : Public) (e : Extents) (a : Address) : Prop :=
  (region p.next e.next).Contains a ∨ (region p.magnitude e.magnitude).Contains a

theorem ByteFrame.image {os : OS} {l : Load os.profile} {g : Guest} {m : Memory}
    (h : Loaded os l g)
    (f : ByteFrame (OutputRange (key (os := os) l g.state) g.extents) g.state.mem m) :
    HasImage l.actualEntry m := by
  let p := key (os := os) l g.state
  have gc : (region p.entry 256).Valid := h.geometry.codeValid
  refine image_of_agrees _ _ _ h.imageLoaded f.1 ?_
  intro i hi
  apply f.2
  have code := contains_of_index p.entry gc hi
  intro output
  exact output.elim
    (fun hn => h.geometry.disjoint _ (by simp) _ (by simp only [List.mem_cons]; exact .inr (.inr (.inr (.inl rfl)))) _ hn code)
    (fun hm => h.geometry.disjoint _ (by simp) _ (by simp only [List.mem_cons]; exact .inr (.inr (.inr (.inl rfl)))) _ hm code)

theorem ByteFrame.input {os : OS} {l : Load os.profile} {g : Guest} {m : Memory}
    (h : Loaded os l g)
    (f : ByteFrame (OutputRange (key (os := os) l g.state) g.extents) g.state.mem m)
    (i : Nat) (hi : i < g.extents.input) :
    m.read8 (address (r64 g.state .x0) i) = g.state.mem.read8 (address (r64 g.state .x0) i) := by
  let p := key (os := os) l g.state
  have input := contains_of_index p.input h.geometry.inputValid hi
  apply f.read8
  intro output
  exact output.elim
    (fun hn => h.geometry.disjoint _ (by simp) _ (by simp only [List.mem_cons]; exact .inl rfl) _ hn input)
    (fun hm => h.geometry.disjoint _ (by simp) _ (by simp only [List.mem_cons]; exact .inl rfl) _ hm input)

theorem Frame.refl (s : State) : Frame s s := ⟨fun _ _ => rfl, rfl⟩

theorem Frame.trans {s t u : State} (st : Frame s t) (tu : Frame t u) : Frame s u := by
  refine ⟨fun i h => (tu.1 i h).trans (st.1 i h), ?_⟩
  cases s
  cases t
  cases u
  simp only [Frame, State.mk.injEq] at st tu
  simp_all

theorem scalarFrame (base : Address) (s : State) (i : Nat) (hi : i < 64) :
    Frame s (scalar base s i) := by
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
    i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
    i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨
    i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨
    i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨
    i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨
    i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (dsimp only [scalar]; try split)
  all_goals first
    | exact Frame.refl s
    | exact ⟨fun _ _ => rfl, rfl⟩
    | refine ⟨?_, rfl⟩
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
      rcases hj with ⟨h0, h3, h8, h9, h10, h11⟩
      change j ≠ 0#5 at h0
      change j ≠ 3#5 at h3
      change j ≠ 8#5 at h8
      change j ≠ 9#5 at h9
      change j ≠ 10#5 at h10
      change j ≠ 11#5 at h11
      simp [State.setPC, State.writeReg64, RegFile.read, RegFile.write, h0, h3, h8, h9, h10, h11]

theorem scalarLive (base : Address) (s : State) (i : Nat) (hi : i < 64) :
    (scalar base s i).status = s.status :=
by
  have eq := congrArg State.status (scalarFrame base s i hi).2
  exact eq

end Quic.DerIntGet.ARM64
