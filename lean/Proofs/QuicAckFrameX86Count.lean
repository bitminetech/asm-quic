import Proofs.QuicAckFrameX86EntryScope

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

structure Measured (a : Invocation os) (x : Input) (s : Cpu) : Prop where
  core : Core a s
  view : SamePacket a.b (original a) (bytes s.mem)
  slot : s.regs.rbx = rangeAt a.b 0
  start : s.regs.rcx = (BitVec.ofNat 64 x.start)
  values : s.regs.r8 = (BitVec.ofNat 64 x.rest.length)
  capacity : s.regs.rax = (BitVec.ofNat 64 (available x))

  flag : Cc.ae.eval s.flags = decide (x.rest.length ≤ available x)

theorem cmpAE (x y : Address) (f : Flags) :
    Cc.ae.eval (Flags.sub .q x y f) = decide (y.toNat ≤ x.toNat) := by
  change (!Cc.b.eval (Flags.sub .q x y f)) = _
  rw [cmpB]
  apply Bool.eq_iff_iff.mpr
  simp
def countLog (b : Buffers) : List Event :=
  [⟨b.entry + 44,4,[(.read,b.space+72,8)]⟩,
   ⟨b.entry + 48,3,[]⟩,
   ⟨b.entry + 51,4,[]⟩,
   ⟨b.entry + 55,4,[]⟩,
   ⟨b.entry + 59,3,[]⟩]

theorem count (e : Loaded l a) (h : Inputs a.b (original a) x) (q : Tested a x s)
    (p14 : At a s 44) (ok : 40 ≤ room x) :
    ∃ t, Runs a (countLog a.b) s t ∧ At a t 62 ∧ Measured a x t := by
  have w := h.countWord e.geometry (mem := bytes s.mem) (fun y hy => p14.frame.outside y hy)
  have sub : BitVec.ofNat 64 (x.rest.length+1) - 1 = BitVec.ofNat 64 x.rest.length := by
    rw [BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ (1 : Address)
  have num : s.mem.readSize .q (s.regs.rdi+72) = BitVec.ofNat 64 (x.rest.length+1) := by
    rw [q.space,read_word _ _ w.fit,w.value]
  let u15 := op4c8b4748 s
  have r14 := site14 e p14
  have p15 : At a u15 48 := by
    refine ⟨?_,p14.live,p14.frame⟩
    change s.rip + BitVec.ofNat 64 4 = _
    rw [p14.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u16 := op49ffc8 u15
  have r15 := site15 e p15
  have p16 : At a u16 51 := by
    refine ⟨?_,p15.live,p15.frame⟩
    change u15.rip + BitVec.ofNat 64 3 = _
    rw [p15.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u17 := op4883e820 u16
  have r16 := site16 e p16
  have p17 : At a u17 55 := by
    refine ⟨?_,p16.live,p16.frame⟩
    change u16.rip + BitVec.ofNat 64 4 = _
    rw [p16.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u18 := op48c1e804 u17
  have r17 := site17 e p17
  have p18 : At a u18 59 := by
    refine ⟨?_,p17.live,p17.frame⟩
    change u17.rip + BitVec.ofNat 64 4 = _
    rw [p17.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u19 := op4c39c0 u18
  have r18 := site18 e p18
  have p19 : At a u19 62 := by
    refine ⟨?_,p18.live,p18.frame⟩
    change u18.rip + BitVec.ofNat 64 3 = _
    rw [p18.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have run := r14.append (r15.append (r16.append (r17.append (r18))))
  have values : u19.regs.r8 = BitVec.ofNat 64 x.rest.length := by
    change s.mem.readSize .q (s.regs.rdi+72) - 1 = _
    rw [num,sub]
  have capacity : u19.regs.rax = BitVec.ofNat 64 (available x) := by
    change (s.regs.rax - 32) >>> 4 = _
    rw [q.roomEq,availableValue ok]
  refine ⟨u19,?_,p19,⟨q.core.saved,q.core.sp,q.core.state,q.core.request,q.core.answer,q.core.ambient,q.core.r14,q.core.r15⟩,q.view,q.slot,q.start,values,capacity,?_⟩
  · simp [observe,Ea.addr,Ea.offset,Regs.get,List.cons_append,List.nil_append,p14.pc,p15.pc,p16.pc,p17.pc,p18.pc,q.space] at run
    exact run
  · change Cc.eval .ae (Flags.sub .q u19.regs.rax u19.regs.r8 u18.flags) = _
    rw [cmpAE,values,capacity,restNat h.valid,availableNat]

theorem countScope (e : Loaded l a) (h : Inputs a.b (original a) x) :
    Scoped os.profile a.b (countLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 628 := by cases os <;> rfl
  unfold countLog
  refine Scoped.cons (g.observed (d := 44) (w := 4) (by rw [len];decide) (by decide) (singleAccess ((h.countWord e.geometry (mem := original a) (fun _ _ => rfl)).scope))) ?_
  refine Scoped.cons (g.observed (d := 48) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 51) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 55) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 59) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.AckFrame.X86_64
