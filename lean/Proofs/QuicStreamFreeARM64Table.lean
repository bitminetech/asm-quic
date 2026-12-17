import Proofs.QuicStreamFreeARM64Staged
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

variable {m : Bytes} {i j : Nat} {v : Address}

structure TableCall (a : Invocation os) (s : State) (m : Bytes) (base ret v : Address) : Prop extends Held a m s where
  pc : s.pc = base
  link : reg s 30 = ret
  stack : s.sp = frameBase (buffers a)
  table : reg s 0 = (ptr (buffers a) 928)
  arg : reg s 1 = (inputCell (buffers a))
  out : reg s 2 = (outputCell (buffers a))
  conn : reg s 21 = ptr (buffers a) a.input.layout.conn
  input : wordAt (bytes s.mem) (inputCell (buffers a)) = v

variable {base ret result : Address}

theorem TableCall.ready (e : Loaded load a) (c : TableCall a s m base ret v)
    (d : Directory a.input.layout m a.input.heap.start) :
    LookupReady a s base ret (ptr (buffers a) 928) (inputCell (buffers a))
      (BitVec.ofNat 64 a.input.layout.table) v := by
  have fit : StreamAt.metadataOffset + 8 ≤ (buffers a).extent := by
    have high : 944 ≤ (buffers a).extent := a.input.room.metadata
    unfold StreamAt.metadataOffset
    omega
  have table := c.read e fit
  rw [d.header.streamTable] at table
  refine ⟨c.frame,c.live,c.pc,c.link,c.stack,c.state,c.table,c.arg,c.out,table,?_⟩
  exact (read_word _ _ (inputCell_fit e).fit).trans c.input

theorem TableCall.back (e : Loaded load a) (c : TableCall a s m base ret v)
    (post : Looked a s t ret result) :
    Control a m t ∧ t.pc = ret ∧
      t.mem.read64 (outputCell (buffers a)) = result ∧
      (Wanted a s → Wanted a t) := by
  have h := c.resume e c.stack post
  refine ⟨⟨h.frame,h.view,h.spill,h.live,h.vector,h.thread,h.fpsr,h.reserved,
    h.sp,h.state,h.stream,?_⟩,h.pc,h.result,?_⟩
  · exact (post.kept 21 (by decide) (by decide) (by decide) (by decide)).trans c.conn
  · intro x
    exact (post.kept 22 (by decide) (by decide) (by decide) (by decide)).trans x

theorem index_site (e : Loaded load a) :
    a.calls.index.actualCall = (buffers a).entry + BitVec.ofNat 64 168 := by
  rw [e.link.indexPC e.incoming.1]
  have eq : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  rw [eq]
  cases os <;> rfl

theorem index_setup (e : Loaded load a) (h : Staged a m s 156 v) :
    ∃ t, Runs a ((reverseLog (buffers a)).drop 2) s t ∧
      TableCall a t m a.calls.index.actualEntry (a.calls.index.actualCall + 4) v ∧
      (Wanted a s → Wanted a t) := by
  let c := h.control
  have p39 : At a s 156 := c.atPC h.pc
  let u40 := op910e8360 s
  have r39 := site39 e p39
  have p40 : At a u40 160 := by
    refine ⟨?_,p39.live,p39.frame⟩
    change s.pc + 4 = _
    rw [p39.pc,BitVec.add_assoc]
    rfl
  let u41 := op910183e1 u40
  have r40 := site40 e p40
  have p41 : At a u41 164 := by
    refine ⟨?_,p39.live,p39.frame⟩
    change u40.pc + 4 = _
    rw [p40.pc,BitVec.add_assoc]
    rfl
  let u42 := op9101a3e2 u41
  have r41 := site41 e p41
  have p42 : At a u42 168 := by
    refine ⟨?_,p39.live,p39.frame⟩
    change u41.pc + 4 = _
    rw [p41.pc,BitVec.add_assoc]
    rfl
  let u43 := op97ffd432 u42
  have r42 := site42 e p42
  refine ⟨u43,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,
    c.state,c.stream⟩,?_,?_,c.sp,?_,congrArg (·+96) c.sp,congrArg (·+104) c.sp,
    c.conn,h.arg⟩,fun w => w⟩
  · exact (((r39.append r40).append r41).append r42)
  · change u42.pc + (-44856) = _
    rw [p42.pc]
    exact index_target e
  · change u42.pc + 4 = _
    rw [p42.pc,index_site e]
  · change reg s 27 + 928 = _
    rw [c.state]; rfl

theorem slot_site (e : Loaded load a) :
    a.calls.slot.actualCall = (buffers a).entry + BitVec.ofNat 64 228 := by
  rw [e.link.slotPC e.incoming.1]
  have eq : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  rw [eq]
  cases os <;> rfl

theorem slot_setup (e : Loaded load a) (h : Staged a m s 216 v) :
    ∃ t, Runs a ((seekLog (buffers a)).drop 4) s t ∧
      TableCall a t m a.calls.slot.actualEntry (a.calls.slot.actualCall + 4) v ∧
      (Wanted a s → Wanted a t) := by
  let c := h.control
  have p54 : At a s 216 := c.atPC h.pc
  let u55 := op910e8360 s
  have r54 := site54 e p54
  have p55 : At a u55 220 := by
    refine ⟨?_,p54.live,p54.frame⟩
    change s.pc + 4 = _
    rw [p54.pc,BitVec.add_assoc]
    rfl
  let u56 := op910183e1 u55
  have r55 := site55 e p55
  have p56 : At a u56 224 := by
    refine ⟨?_,p54.live,p54.frame⟩
    change u55.pc + 4 = _
    rw [p55.pc,BitVec.add_assoc]
    rfl
  let u57 := op9101a3e2 u56
  have r56 := site56 e p56
  have p57 : At a u57 228 := by
    refine ⟨?_,p54.live,p54.frame⟩
    change u56.pc + 4 = _
    rw [p56.pc,BitVec.add_assoc]
    rfl
  let u58 := op97ffd41b u57
  have r57 := site57 e p57
  refine ⟨u58,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,
    c.state,c.stream⟩,?_,?_,c.sp,?_,congrArg (·+96) c.sp,congrArg (·+104) c.sp,
    c.conn,h.arg⟩,fun w => w⟩
  · exact (((r54.append r55).append r56).append r57)
  · change u57.pc + (-44948) = _
    rw [p57.pc]
    exact slot_target e
  · change u57.pc + 4 = _
    rw [p57.pc,slot_site e]
  · change reg s 27 + 928 = _
    rw [c.state]; rfl

end Quic.StreamFree.ARM64
