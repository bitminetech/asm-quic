import Proofs.QuicConnFreeARM64Null
import Proofs.QuicConnFreeARM64Fetch
import Proofs.QuicConnFreeARM64Bound
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicConnFreeFence

namespace Quic.ConnFree.ARM64

open Arm64
open Quic.Baseline Quic.ConnFree.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {m : Bytes} {off i : Nat}
open Quic.StreamFree (shape)
open Quic.HeapAlloc (Heap)

theorem descriptor (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 72) (ring : Ring a s)
    (cap : reg s 9 = BitVec.ofNat 64 a.input.fields.capacity)
    (fit : a.input.fields.descriptor + 24 ≤ (buffers a).extent)
    (aligned : a.input.fields.descriptor % 8 = 0)
    (read : readLE m a.input.fields.descriptor 8 = a.input.fields.history) :
    ∃ t, Runs a (((historyTest (buffers a) a.input.layout a.input.fields.descriptor).drop 1).take 3) s t ∧
      Control a m t ∧ t.pc = (buffers a).entry + BitVec.ofNat 64 84 ∧
      Ring a t ∧ reg t 0 = BitVec.ofNat 64 a.input.fields.history := by
  have p0 := c.atPC (off := 72) pc
  have bound : a.input.fields.descriptor + 8 ≤ (buffers a).extent := by omega
  let u1 := op8b16036a s
  have r0 := site18 e p0
  have p1 : At a u1 76 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  let u2 := op8b091d4a u1
  have r1 := site19 e p1
  have p2 : At a u2 80 := by
    refine ⟨?_,c.live,c.frame⟩
    change u1.pc + 4 = _
    rw [p1.pc,BitVec.add_assoc]
    rfl
  have loc : reg u2 10 = ptr (buffers a) a.input.fields.descriptor := by
    change reg s 27 + reg s 22 + (reg s 9 <<< 7) = _
    rw [c.state,ring.1,cap,scale,BitVec.add_assoc,← BitVec.ofNat_add]
    rfl
  have addr : reg u2 10 + 0 = ptr (buffers a) a.input.fields.descriptor := by rw [loc]; simp
  let u3 := opf9400140 u2
  have value : reg u3 0 = BitVec.ofNat 64 a.input.fields.history := by
    change s.mem.read64 (reg u2 10 + 0) = _
    rw [addr,c.read e bound,read]
  have r2 := site20 e p2 (by rw [addr]; exact p2.frame.read e _ _ (.inl (e.geometry.state bound (by decide))))
  have p3 : At a u3 84 := by
    refine ⟨?_,c.live,c.frame⟩
    change u2.pc + 4 = _
    rw [p2.pc,BitVec.add_assoc]
    rfl
  refine ⟨u3,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.conn⟩,p3.pc,⟨ring.1,ring.2⟩,value⟩
  have run := (r0.append r1).append r2
  simp only [observe,loc,List.cons_append,List.nil_append] at run
  exact run

end Quic.ConnFree.ARM64
