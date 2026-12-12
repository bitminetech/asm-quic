import Proofs.QuicDerIntPutARM64Steps
import Proofs.QuicDerIntPutBaseline
import Std.Tactic.BVDecide

set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Quic.DerIntPut.ARM64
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

theorem preserveWordImage (base p : Address) (m : Memory) (v : Word)
    (img : HasImage base m)
    (apart : ∀ i, i < 8 → ∀ j, j < 120 → address base j ≠ address p i) :
    HasImage base (m.write64 p v) := by
  intro j
  obtain ⟨aligned, exec, word⟩ := img j
  let pc := site base j.val
  have distinct (k : Nat) (hk : k < 4) (i : Nat) (hi : i < 8) :
      address pc k ≠ address p i := by
    have jBound : j.val < 30 := j.isLt
    have addr : address pc k = address base (4*j.val+k) := by
      simp [pc, site, address, BitVec.ofNat_add, BitVec.add_assoc]
    rw [addr]
    exact apart i hi _ (by omega)
  have cell (k : Nat) (hk : k < 4) :
      (m.write64 p v).cells (address pc k) = m.cells (address pc k) :=
    storeOther m p _ v fun i hi => distinct k hk i hi
  have read (k : Nat) (hk : k < 4) :
      (m.write64 p v).read8 (address pc k) = m.read8 (address pc k) := by
    unfold Memory.read8
    rw [cell k hk]
  refine ⟨aligned, ?_, ?_⟩
  · simpa only [Memory.canExec, Memory.allPerm, permWrite] using exec
  · rw [← word]
    change (m.write64 p v).read32 pc = m.read32 pc
    unfold Memory.read32
    have r0 : (m.write64 p v).read8 (pc + 0#64) = m.read8 (pc + 0#64) := read 0 (by decide)
    have r1 : (m.write64 p v).read8 (pc + 1#64) = m.read8 (pc + 1#64) := read 1 (by decide)
    have r2 : (m.write64 p v).read8 (pc + 2#64) = m.read8 (pc + 2#64) := read 2 (by decide)
    have r3 : (m.write64 p v).read8 (pc + 3#64) = m.read8 (pc + 3#64) := read 3 (by decide)
    simp only [r0, r1, r2, r3]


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
    (cells : ∀ j < 120, t.cells (address base j) = m.cells (address base j)) :
    HasImage base t := by
  intro i
  obtain ⟨aligned, exec, word⟩ := img i
  refine ⟨aligned, ?_, ?_⟩
  · simpa [Memory.canExec, Memory.allPerm, perm] using exec
  · rw [← word]
    apply agreeRead32
    intro j hj
    rw [site, address_add]
    have hi : i.val < 30 := i.isLt
    exact cells _ (by omega)

theorem Frame.trans {s t u : State} (st : Frame s t) (tu : Frame t u) : Frame s u := by
  refine ⟨fun i h₀ h₁ h₃ h₄ h₅ => (tu.1 i h₀ h₁ h₃ h₄ h₅).trans
    (st.1 i h₀ h₁ h₃ h₄ h₅), ?_⟩
  cases s
  cases t
  cases u
  simp only [Frame, State.mk.injEq] at st tu
  simp_all

theorem scalarFrame (base : Address) (s : State) (i : Nat) (hi : i < 30) :
    Frame s (scalar base s i) := by
  have index : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 := by omega
  rcases index with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (dsimp only [scalar]; try split)
  all_goals first
    | exact ⟨fun _ _ _ _ _ _ => rfl, rfl⟩
    | refine ⟨?_, rfl⟩
      intro j h0 h1 h3 h4 h5
      simp [State.setPC, State.writeReg64, RegFile.read, RegFile.write, h0, h1, h3, h4, h5]

theorem scalarLive (base : Address) (s : State) (i : Nat) (hi : i < 30) :
    (scalar base s i).status = s.status := by
  have eq := congrArg State.status (scalarFrame base s i hi).2
  exact eq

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

def Outputs (p : Public) (a : Address) : Prop :=
  (region p.dst 35).Contains a ∨ (region p.written 8).Contains a

theorem ByteFrame.image {os : OS} {l : Load os.profile} {s t : State}
    (entry : Loaded os l s) (frame : ByteFrame (Outputs (key (os := os) l s)) s.mem t.mem) :
    HasImage l.actualEntry t.mem := by
  let p := key (os := os) l s
  have gc : (region p.entry 120).Valid := by
    cases os <;> exact entry.geometry.codeValid
  refine image_of_agrees _ _ _ entry.image frame.1 ?_
  intro i hi
  apply frame.2
  have c : (region p.entry 120).Contains (address l.actualEntry i) := contains_address gc hi
  intro out
  rcases out with d | w
  · cases os <;> exact entry.geometry.destinationImage _ d c
  · cases os <;> exact entry.geometry.writtenImage _ w c

theorem ByteFrame.input {os : OS} {l : Load os.profile} {s t : State}
    (entry : Loaded os l s) (frame : ByteFrame (Outputs (key (os := os) l s)) s.mem t.mem)
    (i : Nat) (hi : i < 32) :
    t.mem.read8 (address (src s) i) = s.mem.read8 (address (src s) i) := by
  unfold Memory.read8
  rw [frame.2]
  intro h
  have hsrc := contains_address entry.geometry.sourceValid hi
  exact h.elim (fun d => entry.geometry.destinationSource _ d hsrc)
    (fun w => entry.geometry.writtenSource _ w hsrc)

end Quic.DerIntPut.ARM64
