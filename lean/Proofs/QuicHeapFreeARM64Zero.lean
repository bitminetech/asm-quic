import Proofs.QuicHeapFreeARM64Fetch
import Proofs.QuicHeapFreeReference
import Proofs.QuicHeapAllocARM64Order
import Proofs.QuicHeapAllocARM64Memory

namespace Quic.HeapFree.ARM64

open Arm64 Quic.Baseline Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapAlloc.ARM64 (putReg putReg_same putReg_other le64)

def pcAt (base : Word) (i : Nat) : Word := base + BitVec.ofNat 64 (4 * i)

theorem code_fits {p : Buffers} (leases : Leases p image.length 0) (i : Fin words.length) :
    inside ⟨p.entry, image.length⟩ (pcAt p.entry i.val) 4 := by
  apply Quic.HeapAlloc.Registered.inside_offset (leases.valid _ (by simp))
  · have h : i.val < 60 := i.isLt
    change 4 * i.val + 4 ≤ 240
    omega
  · decide

theorem return_outside {profile : Profile} {load : Load profile} {a : Invocation}
    (e : LoadedEntry load a) (i : Fin words.length) :
    returnPC load ≠ pcAt load.actualEntry i.val := by
  rintro eq
  obtain ⟨_, _, _, _, ret, _, _, _, _⟩ := e.linked
  have loc := code_fits e.leases i
  have yes : (Region.mk load.actualEntry image.length).Contains (returnPC load) := by
    rw [eq]
    change load.actualEntry.toNat ≤ (pcAt load.actualEntry i.val).toNat ∧ _
    have endFits : (pcAt load.actualEntry i.val).toNat + 4 ≤
        load.actualEntry.toNat + image.length := loc.2
    exact ⟨loc.1, by
      change (pcAt load.actualEntry i.val).toNat < load.actualEntry.toNat + image.length
      omega⟩
  exact e.leases.returnOutside (ret.symm ▸ yes)

private theorem preserve_write {s : State} {r q : BitVec 5} {v : Word}
    (neq : q ≠ r) : (putReg s r v).regs.read q = s.regs.read q := by
  unfold putReg State.writeReg64
  by_cases h : r = 31#5 <;> simp [RegFile.read, RegFile.write, h, neq]

def zeroTrace (p : Buffers) : List Event :=
  [⟨pcAt p.entry 0, 4, [(.read, p.offset, 8)]⟩,
   ⟨pcAt p.entry 1, 4, []⟩,
   ⟨pcAt p.entry 58, 4, []⟩,
   ⟨pcAt p.entry 59, 4, []⟩]

set_option maxHeartbeats 1000000 in
theorem zero_execution {os : OS} {load : Load os.profile} {a : Invocation}
    (e : LoadedEntry load a)
    (zero : offsetWord (bytes a.initial.mem) (buffers load.actualEntry a) = 0) :
    let p := buffers load.actualEntry a
    ∃ t, (registered os).run load a (zeroTrace p) t ∧
      (registered os).returned load a t ∧ reg t 0 = 0 ∧ t.mem = a.initial.mem ∧
      ∀ event ∈ zeroTrace p, permitted p image.length 0 event := by
  dsimp only
  let p := buffers load.actualEntry a
  let s := a.initial
  let t1 := (putReg s 1 0).advancePC
  let t2 := t1.setPC (pcAt p.entry 58)
  let t3 := (putReg t2 0 0).advancePC
  let t4 := t3.setPC p.continuation
  have ret : p.continuation = returnPC load := by
    obtain ⟨_, _, _, _, ret, _, _, _, _⟩ := e.linked
    exact ret
  have offsetFits : p.offsetRegion.Valid := e.leases.valid _ (by simp [p])
  have canRead : s.mem.canRead (reg s 1) 8 = true :=
    e.readable _ _ (Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩)
  have readZero : s.mem.read64 (reg s 1) = 0 := by
    apply BitVec.eq_of_toNat_eq
    exact (le64 s.mem p.offset offsetFits).symm.trans zero
  have pc0 : s.pc = pcAt p.entry 0 := by simpa [p, s, pcAt] using e.pc
  have pc1 : t1.pc = pcAt p.entry 1 := by
    change s.pc + 4 = _
    simp [pc0, pcAt]
  have pc2 : t2.pc = pcAt p.entry 58 := rfl
  have pc3 : t3.pc = pcAt p.entry 59 := by
    change t2.pc + 4 = _
    rw [pc2, pcAt, pcAt]
    simp [BitVec.add_assoc]
  have r1 : reg t1 1 = 0 := putReg_same s 1 0 (by decide)
  have r30 : reg t3 30 = p.continuation := by
    have prev := putReg_other s 1 30 0 (by decide)
    rw [show reg t3 30 = reg t2 30 from putReg_other t2 0 30 0 (by decide)]
    exact prev
  have eval0 : (program p.entry).evalInst instructions[0] s = t1 := by
    change Quic.HeapAlloc.ARM64.run p.entry 1 s = t1
    rw [Quic.HeapAlloc.ARM64.effect1 _ _ canRead, readZero]
  have eval1 : (program p.entry).evalInst instructions[1] t1 = t2 := by
    simp only [instructions, List.getElem_cons_succ, List.getElem_cons_zero]
    change (if reg t1 1 == 0 then t1.setPC (t1.pc + 228) else t1.advancePC) = t2
    simp only [r1, BEq.rfl, if_true, pc1]
    unfold t2 pcAt
    simp [BitVec.add_assoc]
  have eval2 : (program p.entry).evalInst instructions[58] t2 = t3 := by
    change Quic.HeapAlloc.ARM64.run p.entry 56 t2 = t3
    exact Quic.HeapAlloc.ARM64.effect56 _ _
  have eval3 : (program p.entry).evalInst instructions[59] t3 = t4 := by
    change Quic.HeapAlloc.ARM64.run p.entry 57 t3 = t4
    rw [Quic.HeapAlloc.ARM64.effect57]
    change t3.setPC (reg t3 30) = t4
    rw [r30]
  have steps : Steps p.entry (zeroTrace p) s t4 := by
    change Steps p.entry
      (observe p.entry 0 s :: observe p.entry 1 t1 :: observe p.entry 58 t2 ::
        observe p.entry 59 t3 :: []) s t4
    apply nextAt ⟨0, by decide⟩ e.image e.live pc0 eval0
    apply nextAt (s := t1) ⟨1, by decide⟩ e.image e.live pc1 eval1
    apply nextAt (s := t2) ⟨58, by decide⟩ e.image e.live pc2 eval2
    apply nextAt (s := t3) ⟨59, by decide⟩ e.image e.live pc3 eval3
    exact .nil _
  refine ⟨t4, ⟨steps, ret⟩, ⟨ret, rfl, e.live, ?_, rfl⟩, ?_, rfl, ?_⟩
  · intro q hq
    have h0 : q ≠ 0#5 := fun eq => (by decide : ¬ (18 ≤ (0#5).toNat)) (eq ▸ hq)
    have h1 : q ≠ 1#5 := fun eq => (by decide : ¬ (18 ≤ (1#5).toNat)) (eq ▸ hq)
    change (putReg t2 0 0).regs.read q = s.regs.read q
    calc
      _ = t2.regs.read q := preserve_write h0
      _ = s.regs.read q := preserve_write (s := s) (v := 0) h1
  · exact putReg_same t2 0 0 (by decide)
  · intro event mem
    simp only [zeroTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact ⟨code_fits e.leases ⟨0, by decide⟩, by
        intro op member
        have : op = (.read, p.offset, 8) := List.mem_singleton.mp member
        subst op
        exact Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩)⟩
    · exact ⟨code_fits e.leases ⟨1, by decide⟩, by simp⟩
    · exact ⟨code_fits e.leases ⟨58, by decide⟩, by simp⟩
    · exact ⟨code_fits e.leases ⟨59, by decide⟩, by simp⟩

end Quic.HeapFree.ARM64
