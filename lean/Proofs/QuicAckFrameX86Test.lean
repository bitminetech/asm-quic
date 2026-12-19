import Proofs.QuicAckFrameX86Core

namespace Quic.AckFrame.X86_64

open X86
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}
def testLog (b : Buffers) : List Event :=
  [⟨b.entry + 6,4,[]⟩,
   ⟨b.entry + 10,3,[]⟩,
   ⟨b.entry + 13,3,[]⟩,
   ⟨b.entry + 16,4,[]⟩,
   ⟨b.entry + 20,3,[]⟩,
   ⟨b.entry + 23,3,[(.read,b.request,8)]⟩,
   ⟨b.entry + 26,5,[]⟩,
   ⟨b.entry + 31,3,[]⟩,
   ⟨b.entry + 34,4,[]⟩]

structure Tested (a : Invocation os) (x : Input) (s : Cpu) : Prop where
  core : Core a s
  view : SamePacket a.b (original a) (bytes s.mem)
  slot : s.regs.rbx = rangeAt a.b 0
  space : s.regs.rdi = a.b.space
  start : s.regs.rcx = BitVec.ofNat 64 x.start
  roomEq : s.regs.rax = BitVec.ofNat 64 (room x)
  flag : Cc.b.eval s.flags = decide (room x < 40)

theorem cmpB (a b : Address) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a.toNat < b.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.subCF, Value.uval, Value.trunc_q]


structure SetUp (a : Invocation os) (s : Cpu) : Prop where
  core : Core a s
  view : SamePacket a.b (original a) (bytes s.mem)
  slot : s.regs.rbx = rangeAt a.b 0
  space : s.regs.rdi = a.b.space
  request : s.regs.rsi = a.b.request

theorem setup (e : Loaded l a) (q : Pushed a s 0 6) :
    ∃ t, Runs a [⟨a.b.entry + 6,4,[]⟩,⟨a.b.entry + 10,3,[]⟩,⟨a.b.entry + 13,3,[]⟩,⟨a.b.entry + 16,4,[]⟩,⟨a.b.entry + 20,3,[]⟩] s t ∧
      At a t 23 ∧ SetUp a t := by
  have p4 := q.atPC
  have space : s.regs.rdi = a.b.space := by rw [q.regs];exact e.space
  have request : s.regs.rsi = a.b.request := by rw [q.regs];exact e.request
  have state : s.regs.rdx = a.b.state := by rw [q.regs];exact e.state
  have answer : s.regs.rcx = a.b.answer := by rw [q.regs];exact e.answer
  let u5 := op4883ec38 s
  have r4 := site4 e p4
  have p5 : At a u5 10 := by
    refine ⟨?_,p4.live,p4.frame⟩
    change s.rip + BitVec.ofNat 64 4 = _
    rw [p4.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u6 := op4989d4 u5
  have r5 := site5 e p5
  have p6 : At a u6 13 := by
    refine ⟨?_,p5.live,p5.frame⟩
    change u5.rip + BitVec.ofNat 64 3 = _
    rw [p5.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u7 := op4889f5 u6
  have r6 := site6 e p6
  have p7 : At a u7 16 := by
    refine ⟨?_,p6.live,p6.frame⟩
    change u6.rip + BitVec.ofNat 64 3 = _
    rw [p6.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u8 := op488d5f50 u7
  have r7 := site7 e p7
  have p8 : At a u8 20 := by
    refine ⟨?_,p7.live,p7.frame⟩
    change u7.rip + BitVec.ofNat 64 4 = _
    rw [p7.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u9 := op4989cd u8
  have r8 := site8 e p8
  have p9 : At a u9 23 := by
    refine ⟨?_,p8.live,p8.frame⟩
    change u8.rip + BitVec.ofNat 64 3 = _
    rw [p8.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have run := r4.append (r5.append (r6.append (r7.append (r8))))
  have slot : u9.regs.rbx = rangeAt a.b 0 := by
    change s.regs.rdi + 80 = _
    rw [space];rfl
  refine ⟨u9,?_,p9,⟨fun j hj => q.saving.words j (Nat.zero_le _) hj,
    ?_,state,request,answer,q.ambient,?_,?_⟩,q.saving.view,slot,space,request⟩
  · simp only [observe,p4.pc,p5.pc,p6.pc,p7.pc,p8.pc] at run
    exact run
  · change s.regs.rsp - 56 = _
    rw [q.sp,← frame_eq _ os,frameBase,buffers];bv_omega
  · change s.regs.r14 = _
    rw [q.regs]
  · change s.regs.r15 = _
    rw [q.regs]

theorem measure (e : Loaded l a) (h : Inputs a.b (original a) x) (q : SetUp a s)
    (p9 : At a s 23) :
    ∃ t, Runs a [⟨a.b.entry + 23,3,[(.read,a.b.request,8)]⟩,⟨a.b.entry + 26,5,[]⟩,⟨a.b.entry + 31,3,[]⟩,⟨a.b.entry + 34,4,[]⟩] s t ∧
      At a t 38 ∧ Tested a x t := by
  have g := e.geometry
  have stable : Stable os.profile a.b (bytes s.mem) (original a) := fun y hy => p9.frame.outside y hy
  have w := h.startWord g stable
  have request := q.request
  have start : s.mem.readSize .q (s.regs.rsi+0) = BitVec.ofNat 64 x.start := by
    rw [request,read_word _ _ w.fit,w.value]
  let u10 := op488b0e s
  have r9 := site9 e p9
  have p10 : At a u10 26 := by
    refine ⟨?_,p9.live,p9.frame⟩
    change s.rip + BitVec.ofNat 64 3 = _
    rw [p9.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u11 := opb8a0040000 u10
  have r10 := site10 e p10
  have p11 : At a u11 31 := by
    refine ⟨?_,p10.live,p10.frame⟩
    change u10.rip + BitVec.ofNat 64 5 = _
    rw [p10.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u12 := op4829c8 u11
  have r11 := site11 e p11
  have p12 : At a u12 34 := by
    refine ⟨?_,p11.live,p11.frame⟩
    change u11.rip + BitVec.ofNat 64 3 = _
    rw [p11.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u13 := op4883f828 u12
  have r12 := site12 e p12
  have p13 : At a u13 38 := by
    refine ⟨?_,p12.live,p12.frame⟩
    change u12.rip + BitVec.ofNat 64 4 = _
    rw [p12.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have run := r9.append (r10.append (r11.append (r12)))
  have room' : u13.regs.rax = BitVec.ofNat 64 (room x) := by
    change (1184 : Address) - s.mem.readSize .q (s.regs.rsi+0) = _
    rw [start,roomValue h.valid]
  refine ⟨u13,?_,p13,⟨q.core.saved,q.core.sp,q.core.state,q.core.request,q.core.answer,
    q.core.ambient,q.core.r14,q.core.r15⟩,q.view,q.slot,q.space,start,room',?_⟩
  · simp [observe,Ea.addr,Ea.offset,Regs.get,List.cons_append,List.nil_append,p9.pc,p10.pc,p11.pc,p12.pc,request] at run
    exact run
  · change Cc.eval .b (Flags.sub .q u13.regs.rax 40 u12.flags) = _
    rw [cmpB,room',roomNat]
    rfl


theorem test (e : Loaded l a) (h : Inputs a.b (original a) x) (q : Pushed a s 0 6) :
    ∃ t, Runs a (testLog a.b) s t ∧ At a t 38 ∧ Tested a x t := by
  obtain ⟨u,head,p,r⟩ := setup e q
  obtain ⟨t,tail,pos,c⟩ := measure e h r p
  exact ⟨t,head.append tail,pos,c⟩

end Quic.AckFrame.X86_64
