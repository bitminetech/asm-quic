import Proofs.QuicIdleResetARM64Ping

namespace Quic.IdleReset.ARM64

open Arm64
open Quic.PTOPeriodUncapped.ARM64 (addr ptr)
open Quic.IdleReset.ARM64.Frame (write64_canRead)

set_option maxRecDepth 5000
set_option maxHeartbeats 3500000

theorem idleStore : IdleStoreExpected := by
  intro base s conn keep ms e
  let q46 := atPC base 46 (putReg s 0 conn)
  let m := s.mem.write64 (conn+idleOffset) (ptr s 9)
  let q47 := atPC base 47 (q46.setMem m)
  let q48 := atPC base 48 (putReg q47 2 keep)
  let q49 := atPC base 49 (putReg q48 9 ms)
  have connLoad := stepSPRead base 45 s 0 16 (by decide) e.image e.alive e.pc e.aligned e.connRead (by decide +kernel)
  rw [e.connSlot] at connLoad
  have conn46 : ptr q46 0 = conn := setSelf _ _ _ (by decide)
  have idle46 : ptr q46 9 = ptr s 9 := setOther s 0 9 conn (by decide) (by decide)
  have store := stepRegStore base 46 q46 9 0 idleOffset (by decide) e.image e.alive rfl
    (by rw [conn46]; exact e.idleWrite) (by decide +kernel)
  rw [conn46, idle46] at store
  have keepLoad := stepSPRead base 47 q47 2 32 (by decide) e.postImage e.alive rfl e.aligned
    (write64_canRead _ _ _ _ _ e.keepSlotRead) (by decide +kernel)
  change Fetched (program base) q47 _ (atPC base 48 (putReg q47 2 (m.read64 (s.sp+32)))) at keepLoad
  rw [e.keepSlot] at keepLoad
  have keep48 : ptr q48 2 = keep := setSelf _ _ _ (by decide)
  have address : keep + 0 = keep := BitVec.add_zero keep
  have msLoad := stepRegRead base 48 q48 9 2 0 (by decide) e.postImage e.alive rfl
    (by rw [keep48, address]; exact write64_canRead _ _ _ _ _ e.keepRead) (by decide +kernel)
  change Fetched (program base) q48 _ (atPC base 49 (putReg q48 9 (m.read64 (ptr q48 2+0)))) at msLoad
  rw [keep48, address, e.keepMs] at msLoad
  refine ⟨q49, append connLoad (append store (append keepLoad msLoad)), rfl, e.alive, rfl, rfl, ?_, ?_, ?_⟩
  · change ptr (putReg q48 9 ms) 0 = _
    rw [setOther _ _ _ _ (by decide) (by decide : (0 : BitVec 5) ≠ 9)]
    change ptr (putReg q47 2 keep) 0 = _
    rw [setOther _ _ _ _ (by decide) (by decide : (0 : BitVec 5) ≠ 2)]
    exact conn46
  · exact setSelf _ _ _ (by decide)
  · intro r r0 r2 r9
    change ptr (putReg q48 9 ms) r = _
    rw [setOther _ _ _ _ (by decide) r9]
    change ptr (putReg q47 2 keep) r = _
    rw [setOther _ _ _ _ (by decide) r2]
    exact setOther _ _ _ _ (by decide) r0

theorem finish : FinishExpected := by
  intro base s fp lr e
  let m := s.mem.write64 (ptr s 0+pingOffset) (ptr s 9)
  let q68 := atPC base 68 (s.setMem m)
  let q69 := atPC base 69 (putReg q68 0 0)
  let q70 := atPC base 70 (putReg (putReg (q69.writeReg64 .sp (s.sp+64)) 29 fp) 30 lr)
  let t := q70.setPC lr
  have store := stepRegStore base 67 s 9 0 pingOffset (by decide) e.image e.alive e.pc
    e.pingWrite (by decide +kernel)
  have zero : Fetched (program base) q68 [plain base 68] q69 :=
    stepMove base 68 q68 0 .MOVZ 0 0 (by decide) e.postImage e.alive rfl (by decide +kernel) rfl
  have restore : Fetched (program base) q69 [(addr base 69, [(s.sp, 16)], [])] q70 := by
    refine step1 base 69 (by decide) q69 q70 (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 64))
      (by decide +kernel) rfl e.alive e.postImage ?_ ?_
    · change (if !q69.spAligned then _ else _) = _
      rw [show q69.spAligned = true from e.aligned]
      change (if !(m.canRead s.sp 8 && m.canRead (s.sp+8) 8) then _ else _) = _
      rw [write64_canRead _ _ _ _ _ e.fpRead, write64_canRead _ _ _ _ _ e.lrRead]
      change (putReg (putReg (q69.writeReg64 .sp (s.sp+64)) 29 (m.read64 s.sp)) 30
        (m.read64 (s.sp+8))).advancePC = _
      rw [e.fpSlot, e.lrSlot]
      exact pcAdvance base 69 _ rfl
    · change (addr base 69, [(q69.sp+0, 16)], []) = _
      rw [show q69.sp + 0 = s.sp from BitVec.add_zero s.sp]
  have lr70 : ptr q70 30 = lr := setSelf _ _ _ (by decide)
  have returned : Fetched (program base) q70 [plain base 70] t := by
    refine step1 base 70 (by decide) q70 t (.ret .lr) (by decide +kernel) rfl e.alive e.postImage ?_ rfl
    change q70.setPC (ptr q70 30) = _
    rw [lr70]
  refine ⟨t, append store (append zero (append restore returned)), rfl, e.alive, rfl, rfl, ?_, ?_, lr70, ?_⟩
  · change ptr (putReg (putReg (q69.writeReg64 .sp (s.sp+64)) 29 fp) 30 lr) 0 = _
    rw [setOther _ _ _ _ (by decide) (by decide : (0 : BitVec 5) ≠ 30),
      setOther _ _ _ _ (by decide) (by decide : (0 : BitVec 5) ≠ 29)]
    exact setSelf _ _ _ (by decide)
  · change ptr (putReg (putReg (q69.writeReg64 .sp (s.sp+64)) 29 fp) 30 lr) 29 = _
    rw [setOther _ _ _ _ (by decide) (by decide : (29 : BitVec 5) ≠ 30)]
    exact setSelf _ _ _ (by decide)
  · intro r r0 r29 r30
    change ptr (putReg (putReg (q69.writeReg64 .sp (s.sp+64)) 29 fp) 30 lr) r = _
    rw [setOther _ _ _ _ (by decide) r30, setOther _ _ _ _ (by decide) r29]
    exact setOther _ _ _ _ (by decide) r0

end Quic.IdleReset.ARM64
