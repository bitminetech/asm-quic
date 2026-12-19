import Expected.QuicTPWriteARM64ABI
import Proofs.QuicTPWriteARM64Prologue

namespace Quic.TPWrite.ARM64

open Arm64
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

open EthLib.Networking.Quic (Varint)

variable {m : Bytes} {xs : List UInt8} {i j : Nat} {x : Input}

def restoreLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 620,4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 624,4,[(.read,spill p b 112,16)]⟩,
   ⟨b.entry + BitVec.ofNat 64 628,4,[(.read,spill p b 96,16)]⟩,
   ⟨b.entry + BitVec.ofNat 64 632,4,[(.read,spill p b 80,16)]⟩,
   ⟨b.entry + BitVec.ofNat 64 636,4,[(.read,spill p b 64,16)]⟩,
   ⟨b.entry + BitVec.ofNat 64 640,4,[]⟩]

theorem restoreScope (e : Loaded l a) : Scoped os.profile a.b (restoreLog os.profile a.b) := by
  have g := e.geometry
  unfold restoreLog
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess (show reads os.profile a.b (spill os.profile a.b 112) 16 from
    .inr (.inr (.inr (Geometry.inStack (g.frameWord (off := 112) (by rw [frameSize os];decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess (show reads os.profile a.b (spill os.profile a.b 96) 16 from
    .inr (.inr (.inr (Geometry.inStack (g.frameWord (off := 96) (by rw [frameSize os];decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess (show reads os.profile a.b (spill os.profile a.b 80) 16 from
    .inr (.inr (.inr (Geometry.inStack (g.frameWord (off := 80) (by rw [frameSize os];decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess (show reads os.profile a.b (spill os.profile a.b 64) 16 from
    .inr (.inr (.inr (Geometry.inStack (g.frameWord (off := 64) (by rw [frameSize os];decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem epilogue {m₀ : Bytes} (e : Loaded l a) (h : Ready a m m₀ x s)
    (saved : Saved os.profile a.b m (spills a)) :
    ∃ t, Runs a (restoreLog os.profile a.b) s t ∧ restores a t ∧ reg t 0 = 0 ∧
      Recorded os.profile a.b m m₀ (bytes t.mem) x := by
  have g := e.geometry
  have p0 := h.pc
  have bank := saved.keep h.data.keeps
  let u1 := op910103ff s
  have r0 := site155 e p0
  have p1 : At a u1 624 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change s.pc + BitVec.ofNat 64 4 = _
    rw [p0.pc,BitVec.add_assoc];rfl
  let u2 := opa94363f7 u1
  have align : u1.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    change (s.sp + 64).toNat % 16 = 0
    rw [h.sp]
    have eq := (g.frameSlot (d := 64) (n := 8) (v := a.b.fp os.profile + 64)
      rfl (by rw [frameSize os];decide) (by decide) (by decide)).2.1
    have := g.fp_aligned
    omega
  have c0 := g.spillCell 112 (by rw [frameSize os];decide) (by decide)
  have a0 : u1.sp+48 = spill os.profile a.b 112 := by
    change s.sp+64+48 = _
    rw [h.sp,spill]
    bv_omega
  have v0 : u1.mem.read64 (u1.sp+48) = reg a.initial 23 := by
    rw [a0,read_word _ _ c0.fit]
    exact bank.value 112 _ (by simp [spills])
  have c1 := g.spillCell 120 (by rw [frameSize os];decide) (by decide)
  have a1 : u1.sp+48+8 = spill os.profile a.b 120 := by
    change s.sp+64+48+8 = _
    rw [h.sp,spill]
    bv_omega
  have v1 : u1.mem.read64 (u1.sp+48+8) = reg a.initial 24 := by
    rw [a1,read_word _ _ c1.fit]
    exact bank.value 120 _ (by simp [spills])
  have r1 := site156 e p1 align
    (p1.frame.read e _ _ (by rw [a0];exact .inr (.inr (.inr c0.read))))
    (p1.frame.read e _ _ (by rw [a1];exact .inr (.inr (.inr c1.read))))
  have p2 : At a u2 628 := by
    refine ⟨?_,p1.live,p1.frame⟩
    change u1.pc + BitVec.ofNat 64 4 = _
    rw [p1.pc,BitVec.add_assoc];rfl
  let u3 := opa9425bf5 u2
  have c2 := g.spillCell 96 (by rw [frameSize os];decide) (by decide)
  have a2 : u2.sp+32 = spill os.profile a.b 96 := by
    change s.sp+64+32 = _
    rw [h.sp,spill]
    bv_omega
  have v2 : u2.mem.read64 (u2.sp+32) = reg a.initial 21 := by
    rw [a2,read_word _ _ c2.fit]
    exact bank.value 96 _ (by simp [spills])
  have c3 := g.spillCell 104 (by rw [frameSize os];decide) (by decide)
  have a3 : u2.sp+32+8 = spill os.profile a.b 104 := by
    change s.sp+64+32+8 = _
    rw [h.sp,spill]
    bv_omega
  have v3 : u2.mem.read64 (u2.sp+32+8) = reg a.initial 22 := by
    rw [a3,read_word _ _ c3.fit]
    exact bank.value 104 _ (by simp [spills])
  have r2 := site157 e p2 align
    (p2.frame.read e _ _ (by rw [a2];exact .inr (.inr (.inr c2.read))))
    (p2.frame.read e _ _ (by rw [a3];exact .inr (.inr (.inr c3.read))))
  have p3 : At a u3 632 := by
    refine ⟨?_,p2.live,p2.frame⟩
    change u2.pc + BitVec.ofNat 64 4 = _
    rw [p2.pc,BitVec.add_assoc];rfl
  let u4 := opa94153f3 u3
  have c4 := g.spillCell 80 (by rw [frameSize os];decide) (by decide)
  have a4 : u3.sp+16 = spill os.profile a.b 80 := by
    change s.sp+64+16 = _
    rw [h.sp,spill]
    bv_omega
  have v4 : u3.mem.read64 (u3.sp+16) = reg a.initial 19 := by
    rw [a4,read_word _ _ c4.fit]
    exact bank.value 80 _ (by simp [spills])
  have c5 := g.spillCell 88 (by rw [frameSize os];decide) (by decide)
  have a5 : u3.sp+16+8 = spill os.profile a.b 88 := by
    change s.sp+64+16+8 = _
    rw [h.sp,spill]
    bv_omega
  have v5 : u3.mem.read64 (u3.sp+16+8) = reg a.initial 20 := by
    rw [a5,read_word _ _ c5.fit]
    exact bank.value 88 _ (by simp [spills])
  have r3 := site158 e p3 align
    (p3.frame.read e _ _ (by rw [a4];exact .inr (.inr (.inr c4.read))))
    (p3.frame.read e _ _ (by rw [a5];exact .inr (.inr (.inr c5.read))))
  have p4 : At a u4 636 := by
    refine ⟨?_,p3.live,p3.frame⟩
    change u3.pc + BitVec.ofNat 64 4 = _
    rw [p3.pc,BitVec.add_assoc];rfl
  let u5 := opa8c67bfd u4
  have c6 := g.spillCell 64 (by rw [frameSize os];decide) (by decide)
  have a6 : u4.sp = spill os.profile a.b 64 := by
    change s.sp+64 = _
    rw [h.sp,spill]
    bv_omega
  have v6 : u4.mem.read64 (u4.sp) = reg a.initial 29 := by
    rw [a6,read_word _ _ c6.fit]
    exact bank.value 64 _ (by simp [spills])
  have c7 := g.spillCell 72 (by rw [frameSize os];decide) (by decide)
  have a7 : u4.sp+8 = spill os.profile a.b 72 := by
    change s.sp+64+8 = _
    rw [h.sp,spill]
    bv_omega
  have v7 : u4.mem.read64 (u4.sp+8) = reg a.initial 30 := by
    rw [a7,read_word _ _ c7.fit]
    exact bank.value 72 _ (by simp [spills])
  have r4 := site159 e p4 align
    (p4.frame.read e _ _ (by rw [a6];exact .inr (.inr (.inr c6.read))))
    (p4.frame.read e _ _ (by rw [a7];exact .inr (.inr (.inr c7.read))))
  have p5 : At a u5 640 := by
    refine ⟨?_,p4.live,p4.frame⟩
    change u4.pc + BitVec.ofNat 64 4 = _
    rw [p4.pc,BitVec.add_assoc];rfl
  let u6 := opd65f03c0 u5
  have r5 := site160 e p5
  have run := r0.append (r1.append (r2.append (r3.append (r4.append (r5)))))
  have steps : Runs a (restoreLog os.profile a.b) s u6 := by
    unfold restoreLog
    rw [← a0,← a2,← a4,← a6]
    exact run
  refine ⟨u6,steps,⟨v7.trans e.returning,?_,p5.live,h.carry.vector,?_,p0.frame.perm⟩,h.status,h.data⟩
  · change s.sp + 64 + 96 = _
    rw [h.sp,e.stack,Buffers.fp,frameSize os]
    bv_omega
  · intro j hj
    have cases : j = 23 ∨ j = 24 ∨ j = 21 ∨ j = 22 ∨ j = 19 ∨ j = 20 ∨ j = 29 ∨ j = 30 ∨ j = 31 ∨
        (j = 18 ∨ 25 ≤ j.toNat ∧ j.toNat < 29) := by bv_omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|keep
    · exact v0
    · exact v1
    · exact v2
    · exact v3
    · exact v4
    · exact v5
    · exact v6
    · exact v7
    · rfl
    · have kept : u6.regs.read j = s.regs.read j := by
        simp only [u6,u5,u4,u3,u2,u1,opd65f03c0,opa8c67bfd,opa94153f3,opa9425bf5,
          opa94363f7,op910103ff,RegFile.read,RegFile.write,
          if_neg (show j ≠ 23 by bv_omega),
          if_neg (show j ≠ 24 by bv_omega),
          if_neg (show j ≠ 21 by bv_omega),
          if_neg (show j ≠ 22 by bv_omega),
          if_neg (show j ≠ 19 by bv_omega),
          if_neg (show j ≠ 20 by bv_omega),
          if_neg (show j ≠ 29 by bv_omega),
          if_neg (show j ≠ 30 by bv_omega)]
      simp [State.readReg64,kept.trans (h.carry.kept j keep)]

end Quic.TPWrite.ARM64
