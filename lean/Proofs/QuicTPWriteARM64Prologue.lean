import Proofs.QuicTPWriteSpills
import Proofs.QuicTPWriteARM64Body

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

def spills (a : Invocation os) : List (Nat × Address) :=
  [(120,reg a.initial 24),
   (112,reg a.initial 23),
   (104,reg a.initial 22),
   (96,reg a.initial 21),
   (88,reg a.initial 20),
   (80,reg a.initial 19),
   (72,reg a.initial 30),
   (64,reg a.initial 29)]

def saveLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 0,4,[(.write,spill p b 64,16)]⟩,
   ⟨b.entry + BitVec.ofNat 64 4,4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 8,4,[(.write,spill p b 80,16)]⟩,
   ⟨b.entry + BitVec.ofNat 64 12,4,[(.write,spill p b 96,16)]⟩,
   ⟨b.entry + BitVec.ofNat 64 16,4,[(.write,spill p b 112,16)]⟩,
   ⟨b.entry + BitVec.ofNat 64 20,4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 24,4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 28,4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 32,4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 36,4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 40,4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 44,4,[(.write,field p b 16,8)]⟩]

theorem frameSize (os : OS) : frame os.profile = 160 := by cases os <;> rfl
theorem workOffset (os : OS) : offset os.profile = 0 := by cases os <;> rfl

theorem saveScope (e : Loaded l a) : Scoped os.profile a.b (saveLog os.profile a.b) := by
  have g := e.geometry
  unfold saveLog
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess (show writes os.profile a.b (spill os.profile a.b 64) 16 from
    .inr (.inr (g.frameWord (off := 64) (by rw [frameSize os];decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess (show writes os.profile a.b (spill os.profile a.b 80) 16 from
    .inr (.inr (g.frameWord (off := 80) (by rw [frameSize os];decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess (show writes os.profile a.b (spill os.profile a.b 96) 16 from
    .inr (.inr (g.frameWord (off := 96) (by rw [frameSize os];decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess (show writes os.profile a.b (spill os.profile a.b 112) 16 from
    .inr (.inr (g.frameWord (off := 112) (by rw [frameSize os];decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess (show writes os.profile a.b (field os.profile a.b 16) 8 from
    .inr (.inr (g.slot (by decide) (by decide)).write)))) ?_
  exact Scoped.empty

theorem prologue (e : Loaded l a) :
    ∃ t, Runs a (saveLog os.profile a.b) a.initial t ∧
      Started os.profile a.b (bytes a.initial.mem) (bytes t.mem) (spills a) ∧
      Cursor a (bytes t.mem) [] 48 t := by
  have g := e.geometry
  have cap := g.slot (i := 16) (by decide) (by decide)
  have b0 := Saving.start os.profile a.b (bytes a.initial.mem)
  have p0 := start e
  have align0 : a.initial.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [e.stack,g.stackAlign];cases os <;> rfl
  let u1 := opa9ba7bfd a.initial
  have c0 := g.spillCell 64 (by rw [frameSize os];decide) (by decide)
  have a0 : a.initial.sp-96 = spill os.profile a.b 64 := by
    change a.initial.sp-96 = _
    rw [e.stack,spill,Buffers.fp,frameSize os]
    bv_omega
  have c1 := g.spillCell 72 (by rw [frameSize os];decide) (by decide)
  have a1 : a.initial.sp-96+8 = spill os.profile a.b 72 := by
    change a.initial.sp-96+8 = _
    rw [e.stack,spill,Buffers.fp,frameSize os]
    bv_omega
  have r0 := site0 e p0 align0
    (p0.frame.write e _ _ (by rw [a0];exact .inr (.inr c0.write)))
    (p0.frame.write e _ _ (by rw [a1];exact .inr (.inr c1.write)))
  let mid0 := {a.initial with mem := a.initial.mem.write64 (spill os.profile a.b 64) (reg a.initial 29)}
  obtain ⟨f0,m0⟩ := store_at e p0.frame (t := mid0) (w := reg a.initial 29)
    (.inr c0.write) (by rfl)
  have b1 := b0.save g (i := 64) (by rw [frameSize os];decide) (by decide)
    (by rw [workOffset os];decide) (by simp) m0
  obtain ⟨f1,m1⟩ := store_at e f0 (t := u1) (w := reg a.initial 30)
    (.inr c1.write) (by dsimp only [mid0];rw [← a0,← a1] <;> rfl)
  have b2 := b1.save g (i := 72) (by rw [frameSize os];decide) (by decide)
    (by rw [workOffset os];decide) (by simp) m1
  have p1 : At a u1 4 := by
    refine ⟨?_,p0.live,f1⟩
    change a.initial.pc + BitVec.ofNat 64 4 = _
    rw [p0.pc,BitVec.add_assoc];rfl
  let u2 := op910003fd u1
  have r1 := site1 e p1
  have p2 : At a u2 8 := by
    refine ⟨?_,p0.live,p1.frame⟩
    change u1.pc + BitVec.ofNat 64 4 = _
    rw [p1.pc,BitVec.add_assoc];rfl
  let u3 := opa90153f3 u2
  have c2 := g.spillCell 80 (by rw [frameSize os];decide) (by decide)
  have a2 : u2.sp+16 = spill os.profile a.b 80 := by
    change a.initial.sp-96+16 = _
    rw [e.stack,spill,Buffers.fp,frameSize os]
    bv_omega
  have c3 := g.spillCell 88 (by rw [frameSize os];decide) (by decide)
  have a3 : u2.sp+16+8 = spill os.profile a.b 88 := by
    change a.initial.sp-96+16+8 = _
    rw [e.stack,spill,Buffers.fp,frameSize os]
    bv_omega
  have align1 : u2.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    change (a.initial.sp - 96).toNat % 16 = 0
    rw [a0]
    have := g.fp_aligned
    have eq := (g.frameSlot (d := 64) (n := 8) (v := spill os.profile a.b 64)
      rfl (by rw [frameSize os];decide) (by decide) (by decide)).2.1
    omega
  have r2 := site2 e p2 align1
    (p2.frame.write e _ _ (by rw [a2];exact .inr (.inr c2.write)))
    (p2.frame.write e _ _ (by rw [a3];exact .inr (.inr c3.write)))
  let mid2 := {u2 with mem := u2.mem.write64 (spill os.profile a.b 80) (reg a.initial 19)}
  obtain ⟨f2,m2⟩ := store_at e p2.frame (t := mid2) (w := reg a.initial 19)
    (.inr c2.write) (by rfl)
  have b3 := b2.save g (i := 80) (by rw [frameSize os];decide) (by decide)
    (by rw [workOffset os];decide) (by simp) m2
  obtain ⟨f3,m3⟩ := store_at e f2 (t := u3) (w := reg a.initial 20)
    (.inr c3.write) (by dsimp only [mid2];rw [← a2,← a3] <;> rfl)
  have b4 := b3.save g (i := 88) (by rw [frameSize os];decide) (by decide)
    (by rw [workOffset os];decide) (by simp) m3
  have p3 : At a u3 12 := by
    refine ⟨?_,p0.live,f3⟩
    change u2.pc + BitVec.ofNat 64 4 = _
    rw [p2.pc,BitVec.add_assoc];rfl
  let u4 := opa9025bf5 u3
  have c4 := g.spillCell 96 (by rw [frameSize os];decide) (by decide)
  have a4 : u3.sp+32 = spill os.profile a.b 96 := by
    change a.initial.sp-96+32 = _
    rw [e.stack,spill,Buffers.fp,frameSize os]
    bv_omega
  have c5 := g.spillCell 104 (by rw [frameSize os];decide) (by decide)
  have a5 : u3.sp+32+8 = spill os.profile a.b 104 := by
    change a.initial.sp-96+32+8 = _
    rw [e.stack,spill,Buffers.fp,frameSize os]
    bv_omega
  have r3 := site3 e p3 align1
    (p3.frame.write e _ _ (by rw [a4];exact .inr (.inr c4.write)))
    (p3.frame.write e _ _ (by rw [a5];exact .inr (.inr c5.write)))
  let mid3 := {u3 with mem := u3.mem.write64 (spill os.profile a.b 96) (reg a.initial 21)}
  obtain ⟨f4,m4⟩ := store_at e p3.frame (t := mid3) (w := reg a.initial 21)
    (.inr c4.write) (by rfl)
  have b5 := b4.save g (i := 96) (by rw [frameSize os];decide) (by decide)
    (by rw [workOffset os];decide) (by simp) m4
  obtain ⟨f5,m5⟩ := store_at e f4 (t := u4) (w := reg a.initial 22)
    (.inr c5.write) (by dsimp only [mid3];rw [← a4,← a5] <;> rfl)
  have b6 := b5.save g (i := 104) (by rw [frameSize os];decide) (by decide)
    (by rw [workOffset os];decide) (by simp) m5
  have p4 : At a u4 16 := by
    refine ⟨?_,p0.live,f5⟩
    change u3.pc + BitVec.ofNat 64 4 = _
    rw [p3.pc,BitVec.add_assoc];rfl
  let u5 := opa90363f7 u4
  have c6 := g.spillCell 112 (by rw [frameSize os];decide) (by decide)
  have a6 : u4.sp+48 = spill os.profile a.b 112 := by
    change a.initial.sp-96+48 = _
    rw [e.stack,spill,Buffers.fp,frameSize os]
    bv_omega
  have c7 := g.spillCell 120 (by rw [frameSize os];decide) (by decide)
  have a7 : u4.sp+48+8 = spill os.profile a.b 120 := by
    change a.initial.sp-96+48+8 = _
    rw [e.stack,spill,Buffers.fp,frameSize os]
    bv_omega
  have r4 := site4 e p4 align1
    (p4.frame.write e _ _ (by rw [a6];exact .inr (.inr c6.write)))
    (p4.frame.write e _ _ (by rw [a7];exact .inr (.inr c7.write)))
  let mid4 := {u4 with mem := u4.mem.write64 (spill os.profile a.b 112) (reg a.initial 23)}
  obtain ⟨f6,m6⟩ := store_at e p4.frame (t := mid4) (w := reg a.initial 23)
    (.inr c6.write) (by rfl)
  have b7 := b6.save g (i := 112) (by rw [frameSize os];decide) (by decide)
    (by rw [workOffset os];decide) (by simp) m6
  obtain ⟨f7,m7⟩ := store_at e f6 (t := u5) (w := reg a.initial 24)
    (.inr c7.write) (by dsimp only [mid4];rw [← a6,← a7] <;> rfl)
  have b8 := b7.save g (i := 120) (by rw [frameSize os];decide) (by decide)
    (by rw [workOffset os];decide) (by simp) m7
  have p5 : At a u5 20 := by
    refine ⟨?_,p0.live,f7⟩
    change u4.pc + BitVec.ofNat 64 4 = _
    rw [p4.pc,BitVec.add_assoc];rfl
  let u6 := opd10103ff u5
  have r5 := site5 e p5
  have p6 : At a u6 24 := by
    refine ⟨?_,p0.live,p5.frame⟩
    change u5.pc + BitVec.ofNat 64 4 = _
    rw [p5.pc,BitVec.add_assoc];rfl
  let u7 := opaa0003f4 u6
  have r6 := site6 e p6
  have p7 : At a u7 28 := by
    refine ⟨?_,p0.live,p6.frame⟩
    change u6.pc + BitVec.ofNat 64 4 = _
    rw [p6.pc,BitVec.add_assoc];rfl
  let u8 := opaa0103f3 u7
  have r7 := site7 e p7
  have p8 : At a u8 32 := by
    refine ⟨?_,p0.live,p7.frame⟩
    change u7.pc + BitVec.ofNat 64 4 = _
    rw [p7.pc,BitVec.add_assoc];rfl
  let u9 := opaa0203f5 u8
  have r8 := site8 e p8
  have p9 : At a u9 36 := by
    refine ⟨?_,p0.live,p8.frame⟩
    change u8.pc + BitVec.ofNat 64 4 = _
    rw [p8.pc,BitVec.add_assoc];rfl
  let u10 := op91002040 u9
  have r9 := site9 e p9
  have p10 : At a u10 40 := by
    refine ⟨?_,p0.live,p9.frame⟩
    change u9.pc + BitVec.ofNat 64 4 = _
    rw [p9.pc,BitVec.add_assoc];rfl
  let u11 := opd2800229 u10
  have r10 := site10 e p10
  have p11 : At a u11 44 := by
    refine ⟨?_,p0.live,p10.frame⟩
    change u10.pc + BitVec.ofNat 64 4 = _
    rw [p10.pc,BitVec.add_assoc];rfl
  let u12 := opf9000be9 u11
  have stack : u11.sp = a.b.fp os.profile := by
    change a.initial.sp-96-64 = _
    rw [e.stack,Buffers.fp,frameSize os]
    bv_omega
  have adr : u11.sp+16 = field os.profile a.b 16 := by
    rw [stack,field,Geometry.work_eq,workOffset os,BitVec.add_assoc];rfl
  have align2 : u11.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [stack];exact g.fp_aligned
  have r11 := site11 e p11 align2
    (p11.frame.write e _ _ (by rw [adr];exact .inr (.inr cap.write)))
  obtain ⟨last,mc⟩ := store_at e p11.frame (t := u12) (w := 17)
    (.inr cap.write) (by rw [← adr];rfl)
  have saved := b8.init g mc
  have p12 : At a u12 48 := by
    refine ⟨?_,p0.live,last⟩
    change u11.pc + BitVec.ofNat 64 4 = _
    rw [p11.pc,BitVec.add_assoc];rfl
  have run := r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9.append (r10.append (r11)))))))))))
  have steps : Runs a (saveLog os.profile a.b) a.initial u12 := by
    unfold saveLog
    rw [← a0,← a2,← a4,← a6,← adr]
    exact run
  refine ⟨u12,steps,saved,p12,saved.data,?_,?_,stack⟩
  · refine ⟨e.config,e.connection,e.answer,rfl,?_⟩
    intro j hj
    simp only [u12,u11,u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,opf9000be9,opd2800229,op91002040,
      opaa0203f5,opaa0103f3,opaa0003f4,opd10103ff,opa90363f7,opa9025bf5,opa90153f3,op910003fd,
      opa9ba7bfd,RegFile.read,RegFile.write,if_neg (show j ≠ 0 by bv_omega),
      if_neg (show j ≠ 9 by bv_omega),if_neg (show j ≠ 19 by bv_omega),
      if_neg (show j ≠ 20 by bv_omega),if_neg (show j ≠ 21 by bv_omega),if_neg (show j ≠ 29 by bv_omega)]
  · change reg a.initial 2 + 8 = _
    rw [e.answer];simp [dest]

end Quic.TPWrite.ARM64
