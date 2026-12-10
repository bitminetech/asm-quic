import Proofs.QuicTlsHashARM64Memory
import Proofs.QuicTlsHashARM64CallRestore
namespace Quic.TlsHash.ARM64
open Arm64
theorem callee_cells (base delta : BitVec 64) (s t : State)
    (post : ShaReturn (relocatedCall base delta s) t) :
    ∀ a, OutOfWrites s a → t.mem.cells a = s.mem.cells a := by
  have raw := post.2.2.2.2.2.2.2.1
  rw [relocated_shape] at raw
  intro a h
  have result := raw a h.1 h.2
  simpa [staged, State.advancePC, State.setPC, State.readReg64,
    State.writeReg64, RegFile.read, RegFile.write, OutOfWrites] using result

theorem restore_ready_after_crypto (base delta : BitVec 64) (s t : State)
    (ready : RestoreReady base s) (separate : FrameSeparated base s)
    (post : ShaReturn (relocatedCall base delta s) t) : RestoreReady base t := by
  have cells := callee_cells base delta s t post
  have rsp : t.sp = s.sp := by
    have k := post.2.1
    rw [relocated_shape] at k
    simpa [staged, State.advancePC, State.setPC, State.writeReg64] using k
  have read : ∀ k : Nat, k < 12 → t.mem.canRead (t.sp + BitVec.ofNat 64 (8*k)) 8 = true := by
    intro k bound
    rw [rsp]
    rw [read_agrees s.mem t.mem _ 8 (fun i hi => cells _ (separate.stack k bound i hi))]
    exact ready.2.1 k bound
  have fetch (off : Nat) (member : off = 40 ∨ off = 44 ∨ off = 48 ∨ off = 52 ∨ off = 56 ∨ off = 60 ∨ off = 64) :
      (program base).fetchMem t.mem (base + BitVec.ofNat 64 off) =
      (program base).fetchMem s.mem (base + BitVec.ofNat 64 off) :=
    fetch_agrees s.mem t.mem base _ (fun i hi => cells _ (separate.code off member i hi))
  refine ⟨?_, read, ?_⟩
  · simpa [State.spAligned, rsp] using ready.1
  · constructor
    · simpa using (fetch 40 (by simp)).trans (by simpa using ready.2.2.fetch1)
    · simpa using (fetch 44 (by simp)).trans (by simpa using ready.2.2.fetch2)
    · simpa using (fetch 48 (by simp)).trans (by simpa using ready.2.2.fetch3)
    · simpa using (fetch 52 (by simp)).trans (by simpa using ready.2.2.fetch4)
    · simpa using (fetch 56 (by simp)).trans (by simpa using ready.2.2.fetch5)
    · simpa using (fetch 60 (by simp)).trans (by simpa using ready.2.2.finalPair)
    · simpa using (fetch 64 (by simp)).trans (by simpa using ready.2.2.ret)

theorem call_restore_protected (run : State → State → Prop) (base delta : BitVec 64)
    (s : State) (layout : TlsLayout s) (pc : s.pc = base + 28)
    (image : CallImage base delta s.mem) (contract : ShaContract run (base + 36 + delta))
    (frame : RestoreReady base s) (separate : FrameSeparated base s) :
    ∃ t, Steps (program base) s (relocatedCall base delta s) ∧
      run (relocatedCall base delta s) t ∧
      Steps (program base) t (restoreFull base t) ∧
      (restoreFull base t).pc = t.mem.read64 (t.sp + 8) ∧
      (restoreFull base t).sp = t.sp + 96 ∧
      (restoreFull base t).readReg64 .x0 = 0 ∧
      ∀ i, i < 32 → UInt8.ofNat ((restoreFull base t).mem.read8
        (s.readReg64 .x0 + 616 + BitVec.ofNat 64 i)).toNat =
        (digest s.mem (s.readReg64 .x0 + 704 + 24)
          (s.mem.read64 (s.readReg64 .x0 + 704 + 16)).toNat).toList[i]! := by
  apply call_restore_conditional run base delta s layout pc image contract
  intro t post
  exact restore_ready_after_crypto base delta s t frame separate post
end Quic.TlsHash.ARM64
