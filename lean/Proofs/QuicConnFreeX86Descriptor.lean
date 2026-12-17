import Proofs.QuicConnFreeX86Null
import Proofs.QuicConnFreeX86Fetch
import Proofs.QuicConnFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicConnFreeFence

namespace Quic.ConnFree.X86_64

open X86
open Quic.Baseline Quic.ConnFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes} {off i : Nat}
open Quic.StreamFree (shape)
open Quic.HeapAlloc (Heap)

theorem descriptor (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 67) (ring : Ring a s)
    (cap : s.regs.rax = BitVec.ofNat 64 a.input.fields.capacity)
    (fit : a.input.fields.descriptor + 24 ≤ (buffers a).extent)
    (aligned : a.input.fields.descriptor % 8 = 0)
    (read : readLE m a.input.fields.descriptor 8 = a.input.fields.history) :
    ∃ t, Runs a (((historyTest (buffers a) a.input.layout a.input.fields.descriptor).drop 1).take 3) s t ∧
      Control a m t ∧ t.rip = (buffers a).entry + BitVec.ofNat 64 78 ∧
      Ring a t ∧ t.regs.rdi = BitVec.ofNat 64 a.input.fields.history := by
  have p0 := c.atPC (off := 67) pc
  have bound : a.input.fields.descriptor + 8 ≤ (buffers a).extent := by omega
  let u1 := op48c1e007 s
  have r0 := site19 e p0
  have p1 : At a u1 71 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 4 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  let u2 : Cpu := {u1 with regs := {u1.regs with rax := u1.regs.rax+u1.regs.r13}, flags := Flags.add .q u1.regs.rax u1.regs.r13 u1.flags, rip := u1.rip+3}
  have r1 := site20 e p1
  have p2 : At a u2 74 := by
    refine ⟨?_,c.live,c.frame⟩
    change u1.rip + 3 = _
    rw [p1.pc,BitVec.add_assoc]
    rfl
  have loc : u2.regs.r15 + u2.regs.rax = ptr (buffers a) a.input.fields.descriptor := by
    change s.regs.r15 + ((s.regs.rax <<< 7) + s.regs.r13) = _
    rw [c.state,ring.1,cap,scale,BitVec.add_comm _ (BitVec.ofNat 64 a.input.fields.ring),
      ← BitVec.ofNat_add]
    rfl
  have addr : u2.regs.r15 + u2.regs.rax + 0 = ptr (buffers a) a.input.fields.descriptor := by rw [loc]; simp
  let u3 : Cpu := {u2 with regs := {u2.regs with rdi := u2.mem.readSize .q (u2.regs.r15+u2.regs.rax+0)}, rip := u2.rip+4}
  have value : u3.regs.rdi = BitVec.ofNat 64 a.input.fields.history := by
    change s.mem.readSize .q (u2.regs.r15 + u2.regs.rax + 0) = _
    rw [addr,c.read e bound,read]
  have r2 := site21 e p2
  have p3 : At a u3 78 := by
    refine ⟨?_,c.live,c.frame⟩
    change u2.rip + 4 = _
    rw [p2.pc,BitVec.add_assoc]
    rfl
  refine ⟨u3,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.conn⟩,p3.pc,⟨ring.1,ring.2⟩,value⟩
  have run := (r0.append r1).append r2
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,Scale.toVal] at run; erw [p0.pc,p1.pc,p2.pc,loc] at run
  exact run

end Quic.ConnFree.X86_64
