import Proofs.QuicTPReadARM64RecoverLog

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

open EthLib.Networking.Quic (Varint)
variable {q : Pending} {src : Address} {data tail : Wire} {v : Varint}

theorem recover (k : ReadKind) (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s (readOffset k + 76) cur wire q)
    (status : reg s 0 = decodedStatus data)
    (reply : Reply os.profile a.b m (bytes s.mem) src last data)
    (ok : (Varint.decodeList data).toOption = some (v,tail)) :
    ∃ t, Route engine os.profile a.b c ((recoverLog k os.profile a.b).map Observation.step) s t ∧
      LoopAt a t (readOffset k + 104) cur wire q ∧
      reg t 0 = src + BitVec.ofNat 64 (Quic.TPRead.width data) ∧
      reg t 1 = BitVec.ofNat 64 v.val ∧ t.mem = s.mem ∧
      (∀ j : BitVec 5, 18 ≤ j.toNat → t.regs.read j = s.regs.read j) := by
  have g := e.geometry
  obtain ⟨wid,val⟩ := reply.result v tail ok
  have source := reply.args.src
  have zero : decodedStatus data = 0 := by rw [decodedStatus,ok]
  rw [zero] at status
  have slot : a.b.fp os.profile + 96 = a.b.slot os.profile := by cases os <;> rfl
  have cell16 : cell os.profile a.b 112 = arg os.profile a.b 16 := by
    rw [arg,← slot]
    change _ = a.b.fp os.profile + 96 + 16
    rw [BitVec.add_assoc];rfl
  rw [← cell16] at wid
  have cell24 : cell os.profile a.b 120 = arg os.profile a.b 24 := by
    rw [arg,← slot]
    change _ = a.b.fp os.profile + 96 + 24
    rw [BitVec.add_assoc];rfl
  rw [← cell24] at val
  have cell32 : cell os.profile a.b 128 = arg os.profile a.b 32 := by
    rw [arg,← slot]
    change _ = a.b.fp os.profile + 96 + 32
    rw [BitVec.add_assoc];rfl
  rw [← cell32] at source
  have p0 := h.pc
  have sp0 := h.sp
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [sp0]
    exact g.fp_aligned
  have r0 := recoverPath0 (s := s) k e h.frame h.live p0 status
  let u1 := recover0 s
  have p1 : u1.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 80) := by
    change s.pc + 4 = _
    rw [p0];simp only [BitVec.add_assoc];cases k <;> rfl
  have r1 := recoverPath1 (s := u1) k e h.frame h.live p1 al
    (Framed.read e h.frame _ _ (by
      change reads os.profile a.b (s.sp+112) 8
      rw [sp0]
      exact .inr (.inr (g.frameRead (d := 112) (by cases os <;> decide) (by decide)))))
    (Framed.read e h.frame _ _ (by
      change reads os.profile a.b (s.sp+112+8) 8
      rw [sp0,BitVec.add_assoc]
      exact .inr (.inr (g.frameRead (d := 120) (by cases os <;> decide) (by decide)))))
  let u2 := recover1 u1
  have p2 : u2.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 84) := by
    change u1.pc + 4 = _
    rw [p1];simp only [BitVec.add_assoc];cases k <;> rfl
  have sp1 : u1.sp = a.b.fp os.profile := sp0
  have r2 := recoverPath2 (s := u2) k e h.frame h.live p2 al
    (Framed.read e h.frame _ _ (by
      change reads os.profile a.b (s.sp+128) 8
      rw [sp0]
      exact .inr (.inr (g.frameRead (d := 128) (by cases os <;> decide) (by decide)))))
  let u3 := recover2 u2
  have p3 : u3.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 88) := by
    change u2.pc + 4 = _
    rw [p2];simp only [BitVec.add_assoc];cases k <;> rfl
  have sp2 : u2.sp = a.b.fp os.profile := sp0
  have r3 := recoverPath3 (s := u3) k e h.frame h.live p3
  let u4 := recover3 u3
  have p4 : u4.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 92) := by
    change u3.pc + 4 = _
    rw [p3];simp only [BitVec.add_assoc];cases k <;> rfl
  have r4 := recoverPath4 (s := u4) k e h.frame h.live p4
  let u5 := recover4 u4
  have p5 : u5.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 104) := by
    change u4.pc + 12 = _
    rw [p4];simp only [BitVec.add_assoc];cases k <;> rfl
  have sourceRead : s.mem.read64 (s.sp+128) = src := by
    rw [sp0]
    change s.mem.read64 (cell os.profile a.b 128) = _
    rw [read_word _ _ (g.frameFit (d := 128) (by cases os <;> decide)),source]
  have widRead : s.mem.read64 (s.sp+112) = BitVec.ofNat 64 (Quic.TPRead.width data) := by
    rw [sp0]
    change s.mem.read64 (cell os.profile a.b 112) = _
    rw [read_word _ _ (g.frameFit (d := 112) (by cases os <;> decide)),wid]
  have valRead : s.mem.read64 (s.sp+112+8) = BitVec.ofNat 64 v.val := by
    rw [sp0,BitVec.add_assoc]
    change s.mem.read64 (cell os.profile a.b 120) = _
    rw [read_word _ _ (g.frameFit (d := 120) (by cases os <;> decide)),val]
  have path : Path engine os.profile a.b (recoverLog k os.profile a.b) s u5 := by
    have steps := r0.append (r1.append (r2.append (r3.append (r4))))
    cases k <;> simpa [observe,readIndex,readOffset,sp1,sp2,recoverLog,cell] using steps
  refine ⟨_,.block path (recoverScope k e),⟨h.frame,h.live,p5,h.sp,h.conn,
    h.cursor,h.stop,h.seen,h.ambient,h.mem⟩,?_,valRead,rfl,?_⟩
  · rw [← sourceRead,← widRead];rfl
  · intro j hj
    have a0 : j ≠ 0 := by intro eq;rw [eq] at hj;contradiction
    have a1 : j ≠ 1 := by intro eq;rw [eq] at hj;contradiction
    have a2 : j ≠ 2 := by intro eq;rw [eq] at hj;contradiction
    simp only [u5,u4,u3,u2,u1,recover0,recover1,recover2,recover3,recover4,
      RegFile.read,RegFile.write,if_neg a0,if_neg a1,if_neg a2]

end Quic.TPRead.ARM64
