import Proofs.QuicStreamNewARM64Place

namespace Quic.StreamNew.ARM64

open Arm64
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

variable {m : Bytes} {i : Nat} {v : Address}

def connCall (p : Buffers) : List Event :=
  [⟨p.entry + 100, 4, []⟩,
   ⟨p.entry + 104, 4, []⟩,
   ⟨p.entry + 108, 4, []⟩,
   ⟨p.entry + 112, 4, []⟩]

structure OwnerCall (a : Invocation os) (s : State) (m : Bytes) (base ret v : Address) : Prop extends Held a m s where
  pc : s.pc = base
  link : reg s 30 = ret
  stack : s.sp = frameBase (buffers a)
  table : reg s 0 = (ptr (buffers a) 912)
  arg : reg s 1 = (inputCell (buffers a))
  out : reg s 2 = (outputCell (buffers a))
  input : wordAt (bytes s.mem) (inputCell (buffers a)) = v

variable {base ret result : Address}

theorem OwnerCall.ready (e : Loaded load a) (c : OwnerCall a s m base ret v)
    (d : readLE m ConnAt.metadataOffset 8 = ConnAt.tableOffset) :
    LookupReady a s base ret (ptr (buffers a) 912) (inputCell (buffers a))
      (BitVec.ofNat 64 ConnAt.tableOffset) v := by
  have fit : ConnAt.metadataOffset + 8 ≤ (buffers a).extent := by
    have high : 944 ≤ (buffers a).extent := (Resources.room (p := buffers a) a.input).metadata
    unfold ConnAt.metadataOffset
    omega
  have table := c.read e fit
  rw [d] at table
  refine ⟨c.frame,c.live,c.pc,c.link,c.stack,c.state,c.table,c.arg,c.out,table,?_⟩
  exact (read_word _ _ (inputCell_fit e).fit).trans c.input

theorem conn_site (e : Loaded load a) :
    a.calls.conn.actualCall = (buffers a).entry + BitVec.ofNat 64 112 := by
  rw [e.link.connPC e.incoming.1]
  have eq : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  rw [eq]
  cases os <;> rfl

theorem conn_setup (e : Loaded load a) (h : Staged a m s 100 v)
    (conn : reg s 19 = ptr (buffers a) a.input.layout.base.conn)
    (req : reg s 21 = (buffers a).offset)
    (slot : reg s 22 = ptr (buffers a) (a.input.layout.base.slot i)) :
    ∃ t, Runs a (connCall (buffers a)) s t ∧
      OwnerCall a t m a.calls.conn.actualEntry (a.calls.conn.actualCall + 4) v ∧
      reg t 21 = (buffers a).offset ∧
      reg t 22 = ptr (buffers a) (a.input.layout.base.slot i) := by
  let c := h.control
  have p25 : At a s 100 := c.atPC h.pc
  let u26 := op910e4360 s
  have r25 := site25 e p25
  have p26 : At a u26 104 := by
    refine ⟨?_,p25.live,p25.frame⟩
    change s.pc + 4 = _
    rw [p25.pc,BitVec.add_assoc]
    rfl
  let u27 := op910183e1 u26
  have r26 := site26 e p26
  have p27 : At a u27 108 := by
    refine ⟨?_,p25.live,p25.frame⟩
    change u26.pc + 4 = _
    rw [p26.pc,BitVec.add_assoc]
    rfl
  let u28 := op9101a3e2 u27
  have r27 := site27 e p27
  have p28 : At a u28 112 := by
    refine ⟨?_,p25.live,p25.frame⟩
    change u27.pc + 4 = _
    rw [p27.pc,BitVec.add_assoc]
    rfl
  let u29 := op97ffd468 u28
  have r28 := site28 e p28
  refine ⟨u29,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,
    c.state,conn⟩,?_,?_,c.sp,?_,congrArg (·+96) c.sp,congrArg (·+104) c.sp,
    h.arg⟩,req,slot⟩
  · exact (((r25.append r26).append r27).append r28)
  · change u28.pc + (-44640) = _
    rw [p28.pc]
    exact conn_target e
  · change u28.pc + 4 = _
    rw [p28.pc,conn_site e]
  · change reg s 27 + 912 = _
    rw [c.state]; rfl

def indexCall (p : Buffers) : List Event :=
  [⟨p.entry + 204, 4, []⟩,
   ⟨p.entry + 208, 4, []⟩,
   ⟨p.entry + 212, 4, []⟩,
   ⟨p.entry + 216, 4, []⟩]

structure IndexCall (a : Invocation os) (s : State) (m : Bytes) (base ret v : Address) : Prop extends Held a m s where
  pc : s.pc = base
  link : reg s 30 = ret
  stack : s.sp = frameBase (buffers a)
  table : reg s 0 = (ptr (buffers a) 928)
  arg : reg s 1 = (inputCell (buffers a))
  out : reg s 2 = (outputCell (buffers a))
  input : wordAt (bytes s.mem) (inputCell (buffers a)) = v

variable {base ret result : Address}

theorem IndexCall.ready (e : Loaded load a) (c : IndexCall a s m base ret v)
    (d : readLE m StreamAt.metadataOffset 8 = a.input.layout.base.table) :
    LookupReady a s base ret (ptr (buffers a) 928) (inputCell (buffers a))
      (BitVec.ofNat 64 a.input.layout.base.table) v := by
  have fit : StreamAt.metadataOffset + 8 ≤ (buffers a).extent := by
    have high : 944 ≤ (buffers a).extent := (Resources.room (p := buffers a) a.input).metadata
    unfold StreamAt.metadataOffset
    omega
  have table := c.read e fit
  rw [d] at table
  refine ⟨c.frame,c.live,c.pc,c.link,c.stack,c.state,c.table,c.arg,c.out,table,?_⟩
  exact (read_word _ _ (inputCell_fit e).fit).trans c.input

theorem index_site (e : Loaded load a) :
    a.calls.index.actualCall = (buffers a).entry + BitVec.ofNat 64 216 := by
  rw [e.link.indexPC e.incoming.1]
  have eq : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  rw [eq]
  cases os <;> rfl

theorem index_setup (e : Loaded load a) (h : Staged a m s 204 v)
    (conn : reg s 19 = ptr (buffers a) a.input.layout.base.conn) :
    ∃ t, Runs a (indexCall (buffers a)) s t ∧
      IndexCall a t m a.calls.index.actualEntry (a.calls.index.actualCall + 4) v := by
  let c := h.control
  have p51 : At a s 204 := c.atPC h.pc
  let u52 := op910e8360 s
  have r51 := site51 e p51
  have p52 : At a u52 208 := by
    refine ⟨?_,p51.live,p51.frame⟩
    change s.pc + 4 = _
    rw [p51.pc,BitVec.add_assoc]
    rfl
  let u53 := op910183e1 u52
  have r52 := site52 e p52
  have p53 : At a u53 212 := by
    refine ⟨?_,p51.live,p51.frame⟩
    change u52.pc + 4 = _
    rw [p52.pc,BitVec.add_assoc]
    rfl
  let u54 := op9101a3e2 u53
  have r53 := site53 e p53
  have p54 : At a u54 216 := by
    refine ⟨?_,p51.live,p51.frame⟩
    change u53.pc + 4 = _
    rw [p53.pc,BitVec.add_assoc]
    rfl
  let u55 := op97ffd46a u54
  have r54 := site54 e p54
  refine ⟨u55,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,
    c.state,conn⟩,?_,?_,c.sp,?_,congrArg (·+96) c.sp,congrArg (·+104) c.sp,
    h.arg⟩⟩
  · exact (((r51.append r52).append r53).append r54)
  · change u54.pc + (-44632) = _
    rw [p54.pc]
    exact index_target e
  · change u54.pc + 4 = _
    rw [p54.pc,index_site e]
  · change reg s 27 + 928 = _
    rw [c.state]; rfl

end Quic.StreamNew.ARM64
