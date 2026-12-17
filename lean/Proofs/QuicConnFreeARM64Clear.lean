import Proofs.QuicConnFreeARM64Exit
import Proofs.QuicConnFreeClear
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

variable {m : Bytes}

theorem frame_write32 (e : Loaded load a) (f : Framed a s) {v : Address}
    (ok : inside (buffers a).stateRegion v 4)
    (store : t.mem = s.mem.write32 v 0) : Framed a t := by
  apply f.extend
  rw [store]
  have h := Quic.StreamDrop.ARM64.MemoryFrame.word32 (allowed := mutableAt os.profile (buffers a))
    s.mem v 0 (fun i hi => e.geometry.write_byte (.inl ok) hi)
  exact ⟨h.outside,h.perm,h.readable⟩

theorem clear_used (e : Loaded load a) (c : Control a m s) (pc : s.pc = (buffers a).entry + 284) :
    ∃ t, Runs a (((epilogue (buffers a) a.input.layout).drop 3).take 2) s t ∧
      Control a ((Write.mk a.input.layout.used 4 0).apply m) t ∧ t.pc = (buffers a).entry + 292 ∧ reg t 0 = 0 := by
  have fit : a.input.layout.conn + 4 + 4 ≤ (buffers a).extent := by
    have := a.input.room.connection
    change a.input.layout.conn + 2520 ≤ (buffers a).extent at this
    omega
  have ok := e.geometry.state fit (by decide)
  have bound : (ptr (buffers a) (a.input.layout.conn + 4)).toNat + 4 ≤ 2^64 :=
    subvalid e.geometry.stateValid ok
  have addr : reg s 19 + 4 = ptr (buffers a) (a.input.layout.conn + 4) := by
    rw [c.conn]; exact ptr_add _ _ 4
  have region : inside (buffers a).stateRegion (reg s 19 + 4) 4 := addr.symm ▸ ok
  have site : At a s 284 := c.atPC pc
  let u := opb900067f s
  have run := site71 e site (Framed.write e c.frame _ _ (.inl region))
  have f : Framed a u := frame_write32 e c.frame region rfl
  have store : bytes u.mem = cleared (bytes s.mem) (ptr (buffers a) (a.input.layout.conn + 4)) := by
    rw [← addr]
    exact store4_bytes _ _ (subvalid e.geometry.stateValid region)
  have change := cleared_view e.geometry c.view fit store
  have next : At a u 288 := by
    refine ⟨?_,c.live,f⟩
    change s.pc + 4 = _
    rw [site.pc,BitVec.add_assoc]
    rfl
  let t := opd2800000 u
  have ran := run.append (site72 e next)
  have ctl : Control a ((Write.mk a.input.layout.used 4 0).apply m) t :=
    ⟨f,change.view,c.spill.keep (fun i hi => change.word e.geometry (spill_scope e i hi)),c.live,
      c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.conn⟩
  refine ⟨t,?_,ctl,?_,rfl⟩
  · simp only [List.cons_append,List.nil_append,observe,c.conn] at ran
    exact ran
  · change u.pc + 4 = _
    rw [next.pc,BitVec.add_assoc]
    rfl

theorem clear_exit (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 272) :
    ∃ t, Runs a (epilogue (buffers a) a.input.layout) s t ∧ Done a (finish a.input.layout m) t := by
  obtain ⟨s0,r1,c0,p1⟩ := wipe_tls e c pc
  obtain ⟨s1,r2,c1,p2⟩ := wipe_sent e c0 p1
  obtain ⟨s2,r3,c2,p3⟩ := wipe_token e c1 p2
  obtain ⟨s3,r4,c3,p4,z3⟩ := clear_used e c2 p3
  obtain ⟨t,ret,done⟩ := restore_exit e c3 p4 z3
  exact ⟨t,((((r1.append r2).append r3).append r4).append ret),done⟩

end Quic.ConnFree.ARM64
