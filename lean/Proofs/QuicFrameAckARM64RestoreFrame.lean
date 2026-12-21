import Proofs.QuicFrameAckARM64Ready

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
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

theorem epilogue (e : Loaded l a) (h : Ready a s) (c : Children Arm64.State)
    {status : Address} (result : reg s 0 = status) :
    ∃ t, Route engine os.profile a.b c ((restoreLog os.profile a.b).map Observation.step) s t ∧
      restores a t ∧ reg t 0 = status ∧ t.mem = s.mem := by
  have g := e.geometry
  let start := s
  have p0 := h.pc
  have sp0 : start.sp = a.b.fp os.profile + 0 := h.sp
  have al : start.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [sp0]
    have h := g.fp_nat
    have alg := g.fp_aligned
    have b := g.below
    have fs : frame os.profile = 224 := by cases os <;> rfl
    rw [writable,fs] at b
    rw [fs] at h
    rw [BitVec.toNat_add,show (0 : Address).toNat = 0 by decide]; omega
  let u1 := exit1 start
  have a0 : start.sp+80 = cell os.profile a.b 80 := by
    change start.sp+80 = _
    rw [sp0]
    unfold cell
    bv_omega
  have v0 : s.mem.read64 (start.sp+80) = reg a.initial 27 := by
    rw [a0,read_word _ _ (g.frameFit (d := 80) (by cases os <;> decide))]
    exact h.bank.value 80 _ (by simp [saved])
  have a1 : start.sp+80+8 = cell os.profile a.b 88 := by
    change start.sp+80+8 = _
    rw [sp0]
    unfold cell
    bv_omega
  have v1 : s.mem.read64 (start.sp+80+8) = reg a.initial 28 := by
    rw [a1,read_word _ _ (g.frameFit (d := 88) (by cases os <;> decide))]
    exact h.bank.value 88 _ (by simp [saved])
  have r0 := atExit1 (s := start) e h.frame h.live p0 al
    (Framed.read e h.frame _ _ (by rw [a0];exact .inr (.inr (.inr (.inr (g.frameRead (d := 80) (by cases os <;> decide) (by decide)))))))
    (Framed.read e h.frame _ _ (by rw [a1];exact .inr (.inr (.inr (.inr (g.frameRead (d := 88) (by cases os <;> decide) (by decide)))))))
  have p1 : u1.pc = a.b.entry + 640 := by
    change start.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := exit2 u1
  have a2 : u1.sp+64 = cell os.profile a.b 64 := by
    change start.sp+64 = _
    rw [sp0]
    unfold cell
    bv_omega
  have v2 : u1.mem.read64 (u1.sp+64) = reg a.initial 25 := by
    rw [a2,read_word _ _ (g.frameFit (d := 64) (by cases os <;> decide))]
    exact h.bank.value 64 _ (by simp [saved])
  have a3 : u1.sp+64+8 = cell os.profile a.b 72 := by
    change start.sp+64+8 = _
    rw [sp0]
    unfold cell
    bv_omega
  have v3 : u1.mem.read64 (u1.sp+64+8) = reg a.initial 26 := by
    rw [a3,read_word _ _ (g.frameFit (d := 72) (by cases os <;> decide))]
    exact h.bank.value 72 _ (by simp [saved])
  have r1 := atExit2 (s := u1) e h.frame h.live p1 al
    (Framed.read e h.frame _ _ (by rw [a2];exact .inr (.inr (.inr (.inr (g.frameRead (d := 64) (by cases os <;> decide) (by decide)))))))
    (Framed.read e h.frame _ _ (by rw [a3];exact .inr (.inr (.inr (.inr (g.frameRead (d := 72) (by cases os <;> decide) (by decide)))))))
  have p2 : u2.pc = a.b.entry + 644 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := exit3 u2
  have a4 : u2.sp+48 = cell os.profile a.b 48 := by
    change start.sp+48 = _
    rw [sp0]
    unfold cell
    bv_omega
  have v4 : u2.mem.read64 (u2.sp+48) = reg a.initial 23 := by
    rw [a4,read_word _ _ (g.frameFit (d := 48) (by cases os <;> decide))]
    exact h.bank.value 48 _ (by simp [saved])
  have a5 : u2.sp+48+8 = cell os.profile a.b 56 := by
    change start.sp+48+8 = _
    rw [sp0]
    unfold cell
    bv_omega
  have v5 : u2.mem.read64 (u2.sp+48+8) = reg a.initial 24 := by
    rw [a5,read_word _ _ (g.frameFit (d := 56) (by cases os <;> decide))]
    exact h.bank.value 56 _ (by simp [saved])
  have r2 := atExit3 (s := u2) e h.frame h.live p2 al
    (Framed.read e h.frame _ _ (by rw [a4];exact .inr (.inr (.inr (.inr (g.frameRead (d := 48) (by cases os <;> decide) (by decide)))))))
    (Framed.read e h.frame _ _ (by rw [a5];exact .inr (.inr (.inr (.inr (g.frameRead (d := 56) (by cases os <;> decide) (by decide)))))))
  have p3 : u3.pc = a.b.entry + 648 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := exit4 u3
  have a6 : u3.sp+32 = cell os.profile a.b 32 := by
    change start.sp+32 = _
    rw [sp0]
    unfold cell
    bv_omega
  have v6 : u3.mem.read64 (u3.sp+32) = reg a.initial 21 := by
    rw [a6,read_word _ _ (g.frameFit (d := 32) (by cases os <;> decide))]
    exact h.bank.value 32 _ (by simp [saved])
  have a7 : u3.sp+32+8 = cell os.profile a.b 40 := by
    change start.sp+32+8 = _
    rw [sp0]
    unfold cell
    bv_omega
  have v7 : u3.mem.read64 (u3.sp+32+8) = reg a.initial 22 := by
    rw [a7,read_word _ _ (g.frameFit (d := 40) (by cases os <;> decide))]
    exact h.bank.value 40 _ (by simp [saved])
  have r3 := atExit4 (s := u3) e h.frame h.live p3 al
    (Framed.read e h.frame _ _ (by rw [a6];exact .inr (.inr (.inr (.inr (g.frameRead (d := 32) (by cases os <;> decide) (by decide)))))))
    (Framed.read e h.frame _ _ (by rw [a7];exact .inr (.inr (.inr (.inr (g.frameRead (d := 40) (by cases os <;> decide) (by decide)))))))
  have p4 : u4.pc = a.b.entry + 652 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := exit5 u4
  have a8 : u4.sp+16 = cell os.profile a.b 16 := by
    change start.sp+16 = _
    rw [sp0]
    unfold cell
    bv_omega
  have v8 : u4.mem.read64 (u4.sp+16) = reg a.initial 19 := by
    rw [a8,read_word _ _ (g.frameFit (d := 16) (by cases os <;> decide))]
    exact h.bank.value 16 _ (by simp [saved])
  have a9 : u4.sp+16+8 = cell os.profile a.b 24 := by
    change start.sp+16+8 = _
    rw [sp0]
    unfold cell
    bv_omega
  have v9 : u4.mem.read64 (u4.sp+16+8) = reg a.initial 20 := by
    rw [a9,read_word _ _ (g.frameFit (d := 24) (by cases os <;> decide))]
    exact h.bank.value 24 _ (by simp [saved])
  have r4 := atExit5 (s := u4) e h.frame h.live p4 al
    (Framed.read e h.frame _ _ (by rw [a8];exact .inr (.inr (.inr (.inr (g.frameRead (d := 16) (by cases os <;> decide) (by decide)))))))
    (Framed.read e h.frame _ _ (by rw [a9];exact .inr (.inr (.inr (.inr (g.frameRead (d := 24) (by cases os <;> decide) (by decide)))))))
  have p5 : u5.pc = a.b.entry + 656 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := exit6 u5
  have a10 : u5.sp = cell os.profile a.b 0 := by
    change start.sp = _
    rw [sp0]
    unfold cell
    bv_omega
  have v10 : u5.mem.read64 (u5.sp) = reg a.initial 29 := by
    rw [a10,read_word _ _ (g.frameFit (d := 0) (by cases os <;> decide))]
    exact h.bank.value 0 _ (by simp [saved])
  have a11 : u5.sp+8 = cell os.profile a.b 8 := by
    change start.sp+8 = _
    rw [sp0]
    unfold cell
    bv_omega
  have v11 : u5.mem.read64 (u5.sp+8) = reg a.initial 30 := by
    rw [a11,read_word _ _ (g.frameFit (d := 8) (by cases os <;> decide))]
    exact h.bank.value 8 _ (by simp [saved])
  have r5 := atExit6 (s := u5) e h.frame h.live p5 al
    (Framed.read e h.frame _ _ (by rw [a10];exact .inr (.inr (.inr (.inr (g.frameRead (d := 0) (by cases os <;> decide) (by decide)))))))
    (Framed.read e h.frame _ _ (by rw [a11];exact .inr (.inr (.inr (.inr (g.frameRead (d := 8) (by cases os <;> decide) (by decide)))))))
  have p6 : u6.pc = a.b.entry + 660 := by
    change u5.pc + 4 = _
    rw [p5,BitVec.add_assoc];rfl
  let u7 := exit7 u6
  have r6 := atExit7 (s := u6) e h.frame h.live p6
  have run := r0.append (r1.append (r2.append (r3.append (r4.append (r5.append r6)))))
  have steps : Path engine os.profile a.b (restoreLog os.profile a.b) s u7 := by
    unfold restoreLog
    rw [← a0,← a2,← a4,← a6,← a8,← a10]
    exact run
  refine ⟨u7,.block steps (restoreScope e),
    ⟨v11.trans e.returning,?_,h.live,h.ambient.1,?_,h.frame.perm⟩,result,rfl⟩
  · change start.sp + 224 = _
    rw [sp0,e.stack]
    have fs : frame os.profile = 224 := by cases os <;> rfl
    rw [Buffers.fp,fs]
    bv_omega
  · intro j hj
    have cases : j = 27 ∨ j = 28 ∨ j = 25 ∨ j = 26 ∨ j = 23 ∨ j = 24 ∨ j = 21 ∨ j = 22 ∨ j = 19 ∨ j = 20 ∨ j = 29 ∨ j = 30 ∨ j = 18 ∨ j = 31 := by bv_omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact v0
    · exact v1
    · exact v2
    · exact v3
    · exact v4
    · exact v5
    · exact v6
    · exact v7
    · exact v8
    · exact v9
    · exact v10
    · exact v11
    · exact h.ambient.2
    · rfl

end Quic.FrameAck.ARM64
