import Proofs.QuicConnFreeARM64Stage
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

variable {m : Bytes} {i j : Nat} {v : Address}

structure TableCall (a : Invocation os) (s : State) (m : Bytes) (base ret v : Address) : Prop extends Held a m s where
  pc : s.pc = base
  link : reg s 30 = ret
  stack : s.sp = frameBase (buffers a)
  table : reg s 0 = (ptr (buffers a) 928)
  arg : reg s 1 = (inputCell (buffers a))
  out : reg s 2 = (outputCell (buffers a))
  input : wordAt (bytes s.mem) (inputCell (buffers a)) = v

variable {base ret result : Address}

theorem TableCall.ready (e : Loaded load a) (c : TableCall a s m base ret v)
    (d : readLE m StreamAt.metadataOffset 8 = a.input.layout.base.table) :
    LookupReady a s base ret (ptr (buffers a) 928) (inputCell (buffers a))
      (BitVec.ofNat 64 a.input.layout.base.table) v := by
  have fit : StreamAt.metadataOffset + 8 ≤ (buffers a).extent := by
    have high : 944 ≤ (buffers a).extent := a.input.room.metadata
    unfold StreamAt.metadataOffset
    omega
  have table := c.read e fit
  rw [d] at table
  refine ⟨c.frame,c.live,c.pc,c.link,c.stack,c.state,c.table,c.arg,c.out,table,?_⟩
  exact (read_word _ _ (inputCell_fit e).fit).trans c.input

theorem slot_site (e : Loaded load a) :
    a.calls.slot.actualCall = (buffers a).entry + BitVec.ofNat 64 240 := by
  rw [e.link.slotPC e.incoming.1]
  have eq : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  rw [eq]
  cases os <;> rfl

theorem slot_setup (e : Loaded load a) (h : Staged a m s 228 v) :
    ∃ t, Runs a ((slotCall (buffers a)).drop 1) s t ∧
      TableCall a t m a.calls.slot.actualEntry (a.calls.slot.actualCall + 4) v := by
  let c := h.control
  have p57 : At a s 228 := c.atPC h.pc
  let u58 := op910e8360 s
  have r57 := site57 e p57
  have p58 : At a u58 232 := by
    refine ⟨?_,p57.live,p57.frame⟩
    change s.pc + 4 = _
    rw [p57.pc,BitVec.add_assoc]
    rfl
  let u59 := op910183e1 u58
  have r58 := site58 e p58
  have p59 : At a u59 236 := by
    refine ⟨?_,p57.live,p57.frame⟩
    change u58.pc + 4 = _
    rw [p58.pc,BitVec.add_assoc]
    rfl
  let u60 := op9101a3e2 u59
  have r59 := site59 e p59
  have p60 : At a u60 240 := by
    refine ⟨?_,p57.live,p57.frame⟩
    change u59.pc + 4 = _
    rw [p59.pc,BitVec.add_assoc]
    rfl
  let u61 := op97ffdb70 u60
  have r60 := site60 e p60
  refine ⟨u61,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,
    c.state,c.conn⟩,?_,?_,c.sp,?_,congrArg (·+96) c.sp,congrArg (·+104) c.sp,
    h.arg⟩⟩
  · exact (((r57.append r58).append r59).append r60)
  · change u60.pc + (-37440) = _
    rw [p60.pc]
    exact slot_target e
  · change u60.pc + 4 = _
    rw [p60.pc,slot_site e]
  · change reg s 27 + 928 = _
    rw [c.state]; rfl

theorem get_slot (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 224)
    (d : readLE m StreamAt.metadataOffset 8 = a.input.layout.base.table)
    (valid : i < a.input.layout.streams) (x : reg s 20 = BitVec.ofNat 64 i) :
    ∃ t, Runs a (slotCall (buffers a) ++ slotLog (buffers a)) s t ∧
      Control a m t ∧ t.pc = (buffers a).entry + BitVec.ofNat 64 244 ∧
      t.mem.read64 (outputCell (buffers a)) = BitVec.ofNat 64 (a.input.layout.base.slot i) := by
  obtain ⟨y,r1,staged⟩ := stage_slot e c pc x
  obtain ⟨z,r2,call⟩ := slot_setup e staged
  obtain ⟨t,r3,ok⟩ := slot_run e valid (call.ready e d)
  have h := call.resume e call.stack ok
  have ret := h.pc
  rw [slot_site e,BitVec.add_assoc] at ret
  have path := r1.append r2
  rw [List.take_append_drop] at path
  exact ⟨t,path.append r3,⟨h.frame,h.view,h.spill,h.live,h.vector,h.thread,h.fpsr,h.reserved,h.sp,h.state,h.conn⟩,ret,h.result⟩

end Quic.ConnFree.ARM64
