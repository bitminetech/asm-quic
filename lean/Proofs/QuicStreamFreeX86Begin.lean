import Proofs.QuicStreamFreeX86Connect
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

theorem get_conn (e : Loaded load a) (c : AtConn a s) :
    ∃ t, Runs a (connLog (buffers a) a.input.layout) s t ∧
      Resumed a (original a) t ((buffers a).entry + BitVec.ofNat 64 48)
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
  have df : s.flags.df = false := (congrArg Prod.fst c.ambient).trans e.directionClear
  obtain ⟨t,run,post⟩ := conn_run e (s := s)
    ⟨c.frame,c.live,c.pc,c.link,c.stack,df,c.state,c.table,c.owner,c.out,table,owner⟩
  have resumed := c.resume e c.stack post
  rw [conn_site e,BitVec.add_assoc] at resumed
  exact ⟨t,run,resumed⟩

theorem begin_loop (e : Loaded load a)
    (c : Resumed a (original a) s ((buffers a).entry + BitVec.ofNat 64 48)
      (BitVec.ofNat 64 a.input.layout.conn)) :
    ∃ t, Runs a (enteredLog (buffers a)) s t ∧ Control a (original a) t ∧
      t.rip = position (buffers a) (.loop false) := by
  have p15 : At a s 48 := ⟨c.pc,c.live,c.frame⟩
  let u16 := op488b442428 s
  have r15 := site15 e p15
  have p16 : At a u16 53 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 5 = _
    rw [p15.pc,BitVec.add_assoc]
    rfl
  let u17 := op498d0407 u16
  have r16 := site16 e p16
  have p17 : At a u17 57 := by
    refine ⟨?_,c.live,c.frame⟩
    change u16.rip + 4 = _
    rw [p16.pc,BitVec.add_assoc]
    rfl
  let u18 := op4989c4 u17
  have r17 := site17 e p17
  have addr : u18.regs.r12 = ptr (buffers a) a.input.layout.conn := by
    change s.regs.r15 + s.mem.readSize .q (s.regs.rsp+40) = _
    rw [c.state,c.sp]
    exact congrArg ((buffers a).state + ·) c.result
  refine ⟨u18,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.stream,addr⟩,?_⟩
  · have path := ((r15.append r16).append r17)
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,c.sp,p15.pc,p16.pc,p17.pc] at path
    exact path
  · change u17.rip + 3 = _
    rw [p17.pc,BitVec.add_assoc]
    rfl

theorem enter_loop (e : Loaded load a) :
    ∃ t, Runs a (trace (publicKey a.input) .enter) a.initial t ∧
      Control a (original a) t ∧ t.rip = position (buffers a) (.loop false) := by
  obtain ⟨u,r0,h0⟩ := push_all e
  obtain ⟨v,r1,h1⟩ := connect e h0
  obtain ⟨w,r2,h2⟩ := get_conn e h1
  obtain ⟨t,r3,control,pc⟩ := begin_loop e h2
  have init := r0.append r1
  rw [List.take_append_drop] at init
  exact ⟨t,(init.append r2).append r3,control,pc⟩

end Quic.StreamFree.X86_64
