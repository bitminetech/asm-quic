import Expected.QuicTPWriteX86ABI
import Proofs.QuicTPWriteX86Prologue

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

def restoreLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 609,4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 613,2,[(.read,spill p b 104,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 615,2,[(.read,spill p b 112,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 617,1,[(.read,spill p b 120,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 618,1,[(.read,spill p b 128,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 619,1,[(.read,b.sp,8)]⟩]


theorem returnSlot (g : Geometry os.profile a.b) : inside (a.b.stack os.profile) a.b.sp 8 := by
  have := g.below
  have size : os.profile.stack = 8 := by cases os <;> rfl
  simp only [inside,Buffers.stack,g.stack_nat,size]
  omega

theorem returnValue (e : Loaded l a) (f : Framed a s) :
    s.mem.readSize .q a.b.sp = a.b.ret := by
  have g := e.geometry
  have fit : a.b.sp.toNat+8 ≤ 2^64 := subvalid g.stack (returnSlot g)
  rw [← e.returning,read_word _ _ fit,read_word _ _ fit]
  apply congrArg (BitVec.ofNat 64)
  apply Quic.StreamDropRx.readLE_agree
  intro i hi
  have pos : (a.b.sp + BitVec.ofNat 64 i).toNat = a.b.sp.toNat + i :=
    Quic.HeapAlloc.Registered.offset_nat (r := ⟨a.b.sp,8⟩) fit (d := i) (w := 1) hi (by decide)
  have atStack := offset_in g.stack (returnSlot g) hi
  rw [← pos]
  apply f.outside
  refine ⟨fun hit => g.outputApart (r := a.b.stack os.profile) (by simp) _ hit atStack,
    fun hit => g.stateApart (r := a.b.stack os.profile) (by simp) _ hit atStack,?_⟩
  intro hit
  have hi' := g.below
  simp only [Region.Contains,Buffers.scratch,g.stack_nat] at hit
  omega

theorem restoreScope (e : Loaded l a) : Scoped os.profile a.b (restoreLog os.profile a.b) := by
  have g := e.geometry
  unfold restoreLog
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess (show reads os.profile a.b (spill os.profile a.b 104) 8 from
    .inr (.inr (.inr (Geometry.inStack (g.frameWord (off := 104) (by rw [frameSize os];decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess (show reads os.profile a.b (spill os.profile a.b 112) 8 from
    .inr (.inr (.inr (Geometry.inStack (g.frameWord (off := 112) (by rw [frameSize os];decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess (show reads os.profile a.b (spill os.profile a.b 120) 8 from
    .inr (.inr (.inr (Geometry.inStack (g.frameWord (off := 120) (by rw [frameSize os];decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess (show reads os.profile a.b (spill os.profile a.b 128) 8 from
    .inr (.inr (.inr (Geometry.inStack (g.frameWord (off := 128) (by rw [frameSize os];decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess (show reads os.profile a.b a.b.sp 8 from .inr (.inr (.inr (returnSlot g)))))) ?_
  exact Scoped.empty

theorem epilogue {m₀ : Bytes} (e : Loaded l a) (h : Ready a m m₀ x s)
    (saved : Saved os.profile a.b m (spills a)) :
    ∃ t, Runs a (restoreLog os.profile a.b) s t ∧ restores a t ∧ t.regs.rax = 0 ∧
      Recorded os.profile a.b m m₀ (bytes t.mem) x := by
  have g := e.geometry
  have p0 := h.pc
  have bank := saved.keep h.data.keeps
  let u1 := op4883c468 s
  have r0 := site153 e p0
  have p1 : At a u1 613 := by
    refine ⟨?_,p0.live,p0.frame.sameMem rfl⟩
    change s.rip + BitVec.ofNat 64 4 = _
    rw [p0.pc,BitVec.add_assoc];rfl
  let u2 := op415d u1
  have c0 := g.spillCell 104 (by rw [frameSize os];decide) (by decide)
  have a0 : u1.regs.rsp = spill os.profile a.b 104 := by
    change s.regs.rsp+104 = _
    rw [h.sp,spill]
    bv_omega
  have v0 : u1.mem.readSize .q (u1.regs.rsp) = a.initial.regs.r13 := by
    change s.mem.readSize .q u1.regs.rsp = _
    rw [a0,read_word _ _ c0.fit]
    exact bank.value 104 _ (by simp [spills])
  have r1 := site154 e p1
  have p2 : At a u2 615 := by
    refine ⟨?_,p1.live,p1.frame.sameMem rfl⟩
    change u1.rip + BitVec.ofNat 64 2 = _
    rw [p1.pc,BitVec.add_assoc];rfl
  let u3 := op415c u2
  have c1 := g.spillCell 112 (by rw [frameSize os];decide) (by decide)
  have a1 : u2.regs.rsp = spill os.profile a.b 112 := by
    change s.regs.rsp+104+8 = _
    rw [h.sp,spill]
    bv_omega
  have v1 : u2.mem.readSize .q (u2.regs.rsp) = a.initial.regs.r12 := by
    change s.mem.readSize .q u2.regs.rsp = _
    rw [a1,read_word _ _ c1.fit]
    exact bank.value 112 _ (by simp [spills])
  have r2 := site155 e p2
  have p3 : At a u3 617 := by
    refine ⟨?_,p2.live,p2.frame.sameMem rfl⟩
    change u2.rip + BitVec.ofNat 64 2 = _
    rw [p2.pc,BitVec.add_assoc];rfl
  let u4 := op5d u3
  have c2 := g.spillCell 120 (by rw [frameSize os];decide) (by decide)
  have a2 : u3.regs.rsp = spill os.profile a.b 120 := by
    change s.regs.rsp+104+8+8 = _
    rw [h.sp,spill]
    bv_omega
  have v2 : u3.mem.readSize .q (u3.regs.rsp) = a.initial.regs.rbp := by
    change s.mem.readSize .q u3.regs.rsp = _
    rw [a2,read_word _ _ c2.fit]
    exact bank.value 120 _ (by simp [spills])
  have r3 := site156 e p3
  have p4 : At a u4 618 := by
    refine ⟨?_,p3.live,p3.frame.sameMem rfl⟩
    change u3.rip + BitVec.ofNat 64 1 = _
    rw [p3.pc,BitVec.add_assoc];rfl
  let u5 := op5b u4
  have c3 := g.spillCell 128 (by rw [frameSize os];decide) (by decide)
  have a3 : u4.regs.rsp = spill os.profile a.b 128 := by
    change s.regs.rsp+104+8+8+8 = _
    rw [h.sp,spill]
    bv_omega
  have v3 : u4.mem.readSize .q (u4.regs.rsp) = a.initial.regs.rbx := by
    change s.mem.readSize .q u4.regs.rsp = _
    rw [a3,read_word _ _ c3.fit]
    exact bank.value 128 _ (by simp [spills])
  have r4 := site157 e p4
  have p5 : At a u5 619 := by
    refine ⟨?_,p4.live,p4.frame.sameMem rfl⟩
    change u4.rip + BitVec.ofNat 64 1 = _
    rw [p4.pc,BitVec.add_assoc];rfl
  let u6 := opc3 u5
  have sp : u5.regs.rsp = a.b.sp := by
    change s.regs.rsp+104+8+8+8+8 = _
    rw [h.sp,Buffers.fp,frameSize os]
    bv_omega
  have ret : u5.mem.readSize .q u5.regs.rsp = a.b.ret := by
    rw [sp];exact returnValue e p5.frame
  have r5 := site158 e p5 (by rw [ret];exact e.canonicalReturn)
  have run := r0.append (r1.append (r2.append (r3.append (r4.append (r5)))))
  have steps : Runs a (restoreLog os.profile a.b) s u6 := by
    unfold restoreLog
    simp [observe,p0.pc,p1.pc,p2.pc,p3.pc,p4.pc,p5.pc] at run
    rw [← a0,← a1,← a2,← a3,← sp]
    exact run
  have ambient : Quic.HeapFree.X86_64.ambient u6 = Quic.HeapFree.X86_64.ambient s := by
    simp only [Quic.HeapFree.X86_64.ambient,u6,u5,u4,u3,u2,u1,opc3,op5b,op5d,op415c,op415d,op4883c468]
    rfl
  have status : u6.regs.rax = 0 := by
    simp only [u6,u5,u4,u3,u2,u1,opc3,op5b,op5d,op415c,op415d,op4883c468,h.status]
  have mem : u6.mem = s.mem := by
    simp only [u6,u5,u4,u3,u2,u1,opc3,op5b,op5d,op415c,op415d,op4883c468]
  refine ⟨u6,steps,⟨ret,?_,p5.live,?_,ambient.trans h.carry.ambient⟩,status,by rw [mem];exact h.data⟩
  · change u5.regs.rsp + 8 = _
    rw [sp,e.stack]
  · intro j hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
    · exact v3
    · exact v2
    · exact v1
    · exact v0
    all_goals simp only [Regs.get,u6,u5,u4,u3,u2,u1,opc3,op5b,op5d,op415c,op415d,op4883c468,
      h.carry.r14,h.carry.r15]

end Quic.TPWrite.X86_64
