import Proofs.QuicStreamFreeX86Pop
import Proofs.QuicStreamFreeClear
import Proofs.QuicStreamFreeX86Fetch
import Proofs.QuicStreamFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.X86_64

open X86
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes}

theorem frame_write32 (e : Loaded load a) (f : Framed a s) {v : Address}
    (ok : inside (buffers a).stateRegion v 4)
    (store : t.mem = s.mem.writeSize .d v 0) : Framed a t := by
  apply f.extend
  rw [store]
  exact fun q no => Quic.HeapAlloc.X86_64.writeN_other s.mem v q 0 4
    (fun i hi eq => no (eq ▸ e.geometry.write_byte (.inl ok) hi))

theorem clear_used (e : Loaded load a) (c : Control a m s) (pc : s.rip = position (buffers a) .unlinked) :
    ∃ t, Runs a ((epilogue (buffers a) a.input.layout).take 2) s t ∧
      Control a ((clear a.input.layout).apply m) t ∧ t.rip = (buffers a).entry + 281 ∧ t.regs.rax = 0 := by
  have fit : a.input.layout.stream + 4 + 4 ≤ (buffers a).extent := by
    have := a.input.room.stream
    change a.input.layout.stream + 352 ≤ (buffers a).extent at this
    omega
  have ok := e.geometry.state fit (by decide)
  have bound : (ptr (buffers a) (a.input.layout.stream + 4)).toNat + 4 ≤ 2^64 :=
    subvalid e.geometry.stateValid ok
  have addr : s.regs.rbp + 4 = ptr (buffers a) (a.input.layout.stream + 4) := by
    rw [c.stream]; exact ptr_add _ _ 4
  have region : inside (buffers a).stateRegion (s.regs.rbp + 4) 4 := addr.symm ▸ ok
  have site : At a s 272 := c.atPC pc
  let u := opc7450400000000 s
  have run := site69 e site
  have f : Framed a u := frame_write32 e c.frame region rfl
  have store : bytes u.mem = cleared (bytes s.mem) (ptr (buffers a) (a.input.layout.stream + 4)) := by
    rw [← addr]
    exact store4_bytes _ _ (subvalid e.geometry.stateValid region)
  have change := cleared_view e.geometry c.view fit store
  have next : At a u 279 := by
    refine ⟨?_,c.live,f⟩
    change s.rip + 7 = _
    rw [site.pc,BitVec.add_assoc]
    rfl
  let t := op31c0 u
  have ran := run.append (site70 e next)
  have ctl : Control a ((clear a.input.layout).apply m) t :=
    ⟨f,change.view,c.spill.keep (fun i hi => change.word e.geometry (spill_scope e i hi)),c.live,
      c.ambient,c.sp,c.state,c.stream,c.conn⟩
  refine ⟨t,?_,ctl,?_,rfl⟩
  · have mid := next.pc
    unfold u at mid
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,c.stream,site.pc,mid] at ran
    exact ran
  · change u.rip + 2 = _
    rw [next.pc,BitVec.add_assoc]
    rfl

end Quic.StreamFree.X86_64
