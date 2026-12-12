import Proofs.QuicHeapAllocARM64Unlink

namespace Quic.HeapAlloc.ARM64
open Arm64 Registered Quic.Baseline

def successorPrev (s : State) : Word := reg s 8 + reg s 15 + 16

set_option maxHeartbeats 1000000 in
theorem clear_successor_prev {p : Buffers} {s : State}
    (img : HasImage p.entry s.mem) (live : s.status = .Running)
    (pc : s.pc = pcAt p.entry 31) (write : s.mem.canWrite (successorPrev s) 8 = true)
    (apart : CodeApart p.entry (successorPrev s) 8) :
    ∃ t, Steps p.entry [plain p.entry 31,
      ⟨pcAt p.entry 32, 4, some (.write, successorPrev s, 8)⟩] s t ∧
      t.pc = pcAt p.entry 33 ∧
      t.mem = s.mem.write64 (successorPrev s) (reg s 13) ∧ HasImage p.entry t.mem ∧
      t.status = s.status ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧
      (∀ r : BitVec 5, r ≠ 15 → reg t r = reg s r) ∧ t.regs.read 31 = s.regs.read 31 := by
  let start := reg s 8 + reg s 15
  let a := (putReg s 15 start).advancePC
  let t := (a.setMem (s.mem.write64 (successorPrev s) (reg s 13))).advancePC
  have pcA : a.pc = pcAt p.entry 32 := by
    change s.pc + 4#64 = _
    rw [pc]
    exact pc_plus p.entry 31 1
  have pcT : t.pc = pcAt p.entry 33 := by
    change a.pc + 4#64 = _
    rw [pcA]
    exact pc_plus p.entry 32 1
  have a15 : reg a 15 = start := putReg_same _ _ _ (by decide)
  have a13 : reg a 13 = reg s 13 := putReg_other s 15 13 start (by decide)
  have dest : reg a 15 + 16 = successorPrev s := by rw [a15]; rfl
  have eq : run p.entry 32 a = t := by
    rw [effect32 _ _ (by rw [dest]; exact write), dest, a13]
    rfl
  have events := steps_append (one ⟨31, by decide⟩ img live pc (effect31 p.entry s))
    (one ⟨32, by decide⟩ img live pcA eq)
  change Steps p.entry [plain p.entry 31,
    ⟨pcAt p.entry 32, 4, some (.write, reg a 15 + 16, 8)⟩] s t at events
  rw [dest] at events
  exact ⟨t, events, pcT, rfl, image_write64 img apart (reg s 13), rfl, rfl, rfl,
    fun r h => putReg_other _ _ _ _ h, rfl⟩

end Quic.HeapAlloc.ARM64
