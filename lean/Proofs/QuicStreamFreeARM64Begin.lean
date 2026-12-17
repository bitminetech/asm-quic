import Proofs.QuicStreamFreeARM64Connect
import Proofs.QuicStreamFreeARM64Fetch
import Proofs.QuicStreamFreeARM64Bound
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.ARM64

open Arm64
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

theorem get_conn (e : Loaded load a) (c : AtConn a s) :
    ∃ t, Runs a (connLog (buffers a) a.input.layout) s t ∧
      Resumed a (original a) t ((buffers a).entry + BitVec.ofNat 64 56)
        (BitVec.ofNat 64 a.input.layout.conn) := by
  have tableFit : ConnAt.metadataOffset + 8 ≤ (buffers a).extent := by
    have room : 944 ≤ (buffers a).extent := a.input.room.metadata
    unfold ConnAt.metadataOffset
    omega
  have fit : a.input.layout.stream + 8 + 8 ≤ (buffers a).extent := by
    have room : a.input.layout.stream + 352 ≤ (buffers a).extent := a.input.room.stream
    omega
  have dir : Directory a.input.layout (original a) a.input.heap.start := a.input.input.directory
  have table := c.read e tableFit
  rw [dir.header.connTable] at table
  have arg : readLE (original a) (a.input.layout.stream+8) 8 = a.input.layout.owner :=
    (Links.locate dir.links).2.2.2.1
  have owner := c.read e fit
  rw [arg] at owner
  obtain ⟨t,run,post⟩ := conn_run e (s := s)
    ⟨c.frame,c.live,c.pc,c.link,c.stack,c.state,c.table,c.owner,c.out,table,owner⟩
  have resumed := c.resume e c.stack post
  rw [conn_site e,BitVec.add_assoc] at resumed
  exact ⟨t,run,resumed⟩

theorem begin_loop (e : Loaded load a)
    (c : Resumed a (original a) s ((buffers a).entry + BitVec.ofNat 64 56)
      (BitVec.ofNat 64 a.input.layout.conn)) :
    ∃ t, Runs a (enteredLog (buffers a)) s t ∧ Control a (original a) t ∧
      t.pc = position (buffers a) (.loop false) := by
  have p14 : At a s 56 := ⟨c.pc,c.live,c.frame⟩
  let u15 := opf94037e0 s
  have r14 := site14 e p14 (aligned_sp e c.sp) (by
    rw [c.sp]
    exact c.frame.read e _ _ (.inr (.inr (outputCell_fit e).read)))
  have p15 : At a u15 60 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p14.pc,BitVec.add_assoc]
    rfl
  let u16 := op8b000360 u15
  have r15 := site15 e p15
  have p16 : At a u16 64 := by
    refine ⟨?_,c.live,c.frame⟩
    change u15.pc + 4 = _
    rw [p15.pc,BitVec.add_assoc]
    rfl
  let u17 := opaa0003f5 u16
  have r16 := site16 e p16
  have addr : reg u17 21 = ptr (buffers a) a.input.layout.conn := by
    change reg s 27 + s.mem.read64 (s.sp+104) = _
    rw [c.state,c.sp]
    exact congrArg ((buffers a).state + ·) c.result
  refine ⟨u17,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.stream,addr⟩,?_⟩
  · have path := ((r14.append r15).append r16)
    simp only [observe,List.cons_append,List.nil_append,c.sp] at path
    exact path
  · change u16.pc + 4 = _
    rw [p16.pc,BitVec.add_assoc]
    rfl

theorem enter_loop (e : Loaded load a) :
    ∃ t, Runs a (trace (publicKey a.input) .enter) a.initial t ∧
      Control a (original a) t ∧ t.pc = position (buffers a) (.loop false) := by
  obtain ⟨u,r0,h0⟩ := push_all e
  obtain ⟨v,r1,h1⟩ := connect e h0
  obtain ⟨w,r2,h2⟩ := get_conn e h1
  obtain ⟨t,r3,control,pc⟩ := begin_loop e h2
  have init := r0.append r1
  rw [List.take_append_drop] at init
  exact ⟨t,(init.append r2).append r3,control,pc⟩

end Quic.StreamFree.ARM64
