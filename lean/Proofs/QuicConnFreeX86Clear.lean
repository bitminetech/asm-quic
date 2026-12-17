import Proofs.QuicConnFreeX86Exit
import Proofs.QuicConnFreeClear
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

variable {m : Bytes}

theorem frame_write32 (e : Loaded load a) (f : Framed a s) {v : Address}
    (ok : inside (buffers a).stateRegion v 4)
    (store : t.mem = s.mem.writeSize .d v 0) : Framed a t := by
  apply f.extend
  rw [store]
  exact fun q no => Quic.HeapAlloc.X86_64.writeN_other s.mem v q 0 4
    (fun i hi eq => no (eq ▸ e.geometry.write_byte (.inl ok) hi))

theorem clear_used (e : Loaded load a) (c : Control a m s) (pc : s.rip = (buffers a).entry + 335) (z : s.regs.rax = 0) :
    ∃ t, Runs a (((epilogue (buffers a) a.input.layout).drop 4).take 1) s t ∧
      Control a ((Write.mk a.input.layout.used 4 0).apply m) t ∧ t.rip = (buffers a).entry + 338 ∧ t.regs.rax = 0 := by
  have fit : a.input.layout.conn + 4 + 4 ≤ (buffers a).extent := by
    have := a.input.room.connection
    change a.input.layout.conn + 2520 ≤ (buffers a).extent at this
    omega
  have ok := e.geometry.state fit (by decide)
  have bound : (ptr (buffers a) (a.input.layout.conn + 4)).toNat + 4 ≤ 2^64 :=
    subvalid e.geometry.stateValid ok
  have addr : s.regs.rbx + 4 = ptr (buffers a) (a.input.layout.conn + 4) := by
    rw [c.conn]; exact ptr_add _ _ 4
  have region : inside (buffers a).stateRegion (s.regs.rbx + 4) 4 := addr.symm ▸ ok
  have site : At a s 335 := c.atPC pc
  let u := op894304 s
  have run := site74 e site
  have stored : u.mem = s.mem.writeSize .d (s.regs.rbx + 4) 0 := by
    unfold u op894304
    simp only [z]
    rfl
  have f : Framed a u := frame_write32 e c.frame region stored
  have store : bytes u.mem = cleared (bytes s.mem) (ptr (buffers a) (a.input.layout.conn + 4)) := by
    rw [stored,← addr]
    exact store4_bytes _ _ (subvalid e.geometry.stateValid region)
  have change := cleared_view e.geometry c.view fit store
  have ctl : Control a ((Write.mk a.input.layout.used 4 0).apply m) u :=
    ⟨f,change.view,c.spill.keep (fun i hi => change.word e.geometry (spill_scope e i hi)),c.live,
      c.ambient,c.sp,c.state,c.conn⟩
  refine ⟨u,?_,ctl,?_,z⟩
  · simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at run
    erw [site.pc,c.conn] at run
    exact run
  · change s.rip + 3 = _
    rw [site.pc,BitVec.add_assoc]
    rfl

theorem clear_exit (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 312) :
    ∃ t, Runs a (epilogue (buffers a) a.input.layout) s t ∧ Done a (finish a.input.layout m) t := by
  have p0 := c.atPC (off := 312) pc
  let u1 := op31c0 s
  have r0 := site70 e p0
  have h : Control a m u1 := ⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.conn⟩
  have start : u1.rip = (buffers a).entry + 314 := by
    change s.rip + 2 = _
    rw [pc,BitVec.add_assoc]
    rfl
  simp only [observe,pc] at r0
  obtain ⟨s0,r1,c0,p1,z0⟩ := wipe_tls e h rfl start
  obtain ⟨s1,r2,c1,p2,z1⟩ := wipe_sent e c0 z0 p1
  obtain ⟨s2,r3,c2,p3,z2⟩ := wipe_token e c1 z1 p2
  obtain ⟨s3,r4,c3,p4,z3⟩ := clear_used e c2 p3 z2
  obtain ⟨t,ret,done⟩ := restore_exit e c3 p4 z3
  exact ⟨t,(((((r0.append r1).append r2).append r3).append r4).append ret),done⟩

end Quic.ConnFree.X86_64
