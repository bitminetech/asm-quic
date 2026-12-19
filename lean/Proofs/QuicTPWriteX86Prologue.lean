import Proofs.QuicTPWriteSpills
import Proofs.QuicTPWriteX86Body

namespace Quic.TPWrite.X86_64

open X86
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

open EthLib.Networking.Quic (Varint)

variable {m : Bytes} {xs : List UInt8} {i j : Nat} {x : Input}

def spills (a : Invocation os) : List (Nat × Address) :=
  [(104,a.initial.regs.r13),
   (112,a.initial.regs.r12),
   (120,a.initial.regs.rbp),
   (128,a.initial.regs.rbx)]

def saveLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 0,1,[(.write,spill p b 128,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 1,1,[(.write,spill p b 120,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 2,2,[(.write,spill p b 112,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 4,2,[(.write,spill p b 104,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 6,4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 10,3,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 13,3,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 16,3,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 19,4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 23,9,[(.write,field p b 16,8)]⟩]

theorem frameSize (os : OS) : frame os.profile = 136 := by cases os <;> rfl
theorem workOffset (os : OS) : offset os.profile = 32 := by cases os <;> rfl

theorem saveScope (e : Loaded l a) : Scoped os.profile a.b (saveLog os.profile a.b) := by
  have g := e.geometry
  unfold saveLog
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess (show writes os.profile a.b (spill os.profile a.b 128) 8 from
    .inr (.inr (g.frameWord (off := 128) (by rw [frameSize os];decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess (show writes os.profile a.b (spill os.profile a.b 120) 8 from
    .inr (.inr (g.frameWord (off := 120) (by rw [frameSize os];decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess (show writes os.profile a.b (spill os.profile a.b 112) 8 from
    .inr (.inr (g.frameWord (off := 112) (by rw [frameSize os];decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess (show writes os.profile a.b (spill os.profile a.b 104) 8 from
    .inr (.inr (g.frameWord (off := 104) (by rw [frameSize os];decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess (show writes os.profile a.b (field os.profile a.b 16) 8 from
    .inr (.inr (g.slot (by decide) (by decide)).write)))) ?_
  exact Scoped.empty

theorem Framed.sameMem (f : Framed a s) (same : t.mem = s.mem) : Framed a t := by
  unfold Framed
  rw [same]
  exact f

theorem prologue (e : Loaded l a) :
    ∃ t, Runs a (saveLog os.profile a.b) a.initial t ∧
      Started os.profile a.b (bytes a.initial.mem) (bytes t.mem) (spills a) ∧
      Cursor a (bytes t.mem) [] 32 t := by
  have g := e.geometry
  have cap := g.slot (i := 16) (by decide) (by decide)
  have b0 := Saving.start os.profile a.b (bytes a.initial.mem)
  have p0 := start e
  let u1 := op53 a.initial
  have c0 := g.spillCell 128 (by rw [frameSize os];decide) (by decide)
  have a0 : a.initial.regs.rsp-8 = spill os.profile a.b 128 := by
    change a.initial.regs.rsp-8 = _
    rw [e.stack,spill,Buffers.fp,frameSize os]
    bv_omega
  have r0 := site0 e p0
  obtain ⟨f0,m0⟩ := store_at e p0.frame (t := u1) (w := a.initial.regs.rbx)
    (.inr c0.write) (by rw [← a0] <;> rfl)
  have b1 := b0.save g (i := 128) (by rw [frameSize os];decide) (by decide)
    (by rw [workOffset os];decide) (by simp) m0
  have p1 : At a u1 1 := by
    refine ⟨?_,p0.live,f0⟩
    change a.initial.rip + BitVec.ofNat 64 1 = _
    rw [p0.pc,BitVec.add_assoc];rfl
  let u2 := op55 u1
  have c1 := g.spillCell 120 (by rw [frameSize os];decide) (by decide)
  have a1 : u1.regs.rsp-8 = spill os.profile a.b 120 := by
    change a.initial.regs.rsp-8-8 = _
    rw [e.stack,spill,Buffers.fp,frameSize os]
    bv_omega
  have r1 := site1 e p1
  obtain ⟨f1,m1⟩ := store_at e p1.frame (t := u2) (w := a.initial.regs.rbp)
    (.inr c1.write) (by rw [← a1] <;> rfl)
  have b2 := b1.save g (i := 120) (by rw [frameSize os];decide) (by decide)
    (by rw [workOffset os];decide) (by simp) m1
  have p2 : At a u2 2 := by
    refine ⟨?_,p0.live,f1⟩
    change u1.rip + BitVec.ofNat 64 1 = _
    rw [p1.pc,BitVec.add_assoc];rfl
  let u3 := op4154 u2
  have c2 := g.spillCell 112 (by rw [frameSize os];decide) (by decide)
  have a2 : u2.regs.rsp-8 = spill os.profile a.b 112 := by
    change a.initial.regs.rsp-8-8-8 = _
    rw [e.stack,spill,Buffers.fp,frameSize os]
    bv_omega
  have r2 := site2 e p2
  obtain ⟨f2,m2⟩ := store_at e p2.frame (t := u3) (w := a.initial.regs.r12)
    (.inr c2.write) (by rw [← a2] <;> rfl)
  have b3 := b2.save g (i := 112) (by rw [frameSize os];decide) (by decide)
    (by rw [workOffset os];decide) (by simp) m2
  have p3 : At a u3 4 := by
    refine ⟨?_,p0.live,f2⟩
    change u2.rip + BitVec.ofNat 64 2 = _
    rw [p2.pc,BitVec.add_assoc];rfl
  let u4 := op4155 u3
  have c3 := g.spillCell 104 (by rw [frameSize os];decide) (by decide)
  have a3 : u3.regs.rsp-8 = spill os.profile a.b 104 := by
    change a.initial.regs.rsp-8-8-8-8 = _
    rw [e.stack,spill,Buffers.fp,frameSize os]
    bv_omega
  have r3 := site3 e p3
  obtain ⟨f3,m3⟩ := store_at e p3.frame (t := u4) (w := a.initial.regs.r13)
    (.inr c3.write) (by rw [← a3] <;> rfl)
  have b4 := b3.save g (i := 104) (by rw [frameSize os];decide) (by decide)
    (by rw [workOffset os];decide) (by simp) m3
  have p4 : At a u4 6 := by
    refine ⟨?_,p0.live,f3⟩
    change u3.rip + BitVec.ofNat 64 2 = _
    rw [p3.pc,BitVec.add_assoc];rfl
  let u5 := op4883ec68 u4
  have r4 := site4 e p4
  have p5 : At a u5 10 := by
    refine ⟨?_,p4.live,p4.frame.sameMem rfl⟩
    change u4.rip + BitVec.ofNat 64 4 = _
    rw [p4.pc,BitVec.add_assoc];rfl
  let u6 := op4989fc u5
  have r5 := site5 e p5
  have p6 : At a u6 13 := by
    refine ⟨?_,p5.live,p5.frame.sameMem rfl⟩
    change u5.rip + BitVec.ofNat 64 3 = _
    rw [p5.pc,BitVec.add_assoc];rfl
  let u7 := op4889f3 u6
  have r6 := site6 e p6
  have p7 : At a u7 16 := by
    refine ⟨?_,p6.live,p6.frame.sameMem rfl⟩
    change u6.rip + BitVec.ofNat 64 3 = _
    rw [p6.pc,BitVec.add_assoc];rfl
  let u8 := op4989d5 u7
  have r7 := site7 e p7
  have p8 : At a u8 19 := by
    refine ⟨?_,p7.live,p7.frame.sameMem rfl⟩
    change u7.rip + BitVec.ofNat 64 3 = _
    rw [p7.pc,BitVec.add_assoc];rfl
  let u9 := op488d7a08 u8
  have r8 := site8 e p8
  have p9 : At a u9 23 := by
    refine ⟨?_,p8.live,p8.frame.sameMem rfl⟩
    change u8.rip + BitVec.ofNat 64 4 = _
    rw [p8.pc,BitVec.add_assoc];rfl
  let u10 := op48c744243011000000 u9
  have stack : u9.regs.rsp = a.b.fp os.profile := by
    change a.initial.regs.rsp-8-8-8-8-104 = _
    rw [e.stack,Buffers.fp,frameSize os]
    bv_omega
  have adr : u9.regs.rsp+48 = field os.profile a.b 16 := by
    rw [stack,field,Geometry.work_eq,workOffset os,BitVec.add_assoc];rfl
  have r9 := site9 e p9
  obtain ⟨last,mc⟩ := store_at e p9.frame (t := u10) (w := 17)
    (.inr cap.write) (by rw [← adr];rfl)
  have saved := b4.init g mc
  have p10 : At a u10 32 := by
    refine ⟨?_,p9.live,last⟩
    change u9.rip + BitVec.ofNat 64 9 = _
    rw [p9.pc,BitVec.add_assoc];rfl
  have run := r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9)))))))))
  have steps : Runs a (saveLog os.profile a.b) a.initial u10 := by
    unfold saveLog
    simp [observe,Ea.addr,Ea.offset,Regs.get,p0.pc,p1.pc,p2.pc,p3.pc,p4.pc,p5.pc,p6.pc,p7.pc,p8.pc,p9.pc] at run
    rw [← a0,← a1,← a2,← a3,← adr]
    simp only [BitVec.ofNat_eq_ofNat,BitVec.add_zero]
    exact run
  refine ⟨u10,steps,saved,p10,saved.data,?_,?_,stack⟩
  · constructor <;>
      simp only [Quic.HeapFree.X86_64.ambient,u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,op48c744243011000000,
        op488d7a08,op4989d5,op4889f3,op4989fc,op4883ec68,op4155,op4154,op55,op53,
        e.config,e.connection,e.answer] <;> rfl
  · simp [u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,op48c744243011000000,op488d7a08,op4989d5,
      op4889f3,op4989fc,op4883ec68,op4155,op4154,op55,op53,e.answer,dest]

end Quic.TPWrite.X86_64
