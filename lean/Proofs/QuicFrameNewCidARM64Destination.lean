import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidARM64Activate

namespace Quic.FrameNewCid.ARM64

open Arm64
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)
open Quic.Vget.ARM64 (compareFlags compareCarry)

structure Destination (a : Invocation os) (h : Prefix) (d : Controls) (id : Nat) (m : Bytes)
    (off : Nat) (s : State) : Prop where
  plan : Planned a h d id m s
  dst : reg s 8 = slotBase a.b + BitVec.ofNat 64 off

def currentLog (p : Buffers) : List Event :=
  [⟨p.entry + 340, 4, []⟩]

theorem currentTarget (e : Loaded load a) {h : Prefix} {d : Controls} {id : Nat} {m : Bytes}
    (q : Planned a h d id m s) (p85 : At a s 340) :
    ∃ t, Runs a (currentLog a.b) s t ∧
      Destination a h d id m 104 t ∧ At a t 344 := by
  have c := q.base
  let u86 := op9101a268 s
  have r85 := site85 e p85
  have p86 : At a u86 344 := by
    refine ⟨?_,p85.live,p85.frame⟩
    change s.pc + 4 = _
    rw [p85.pc,BitVec.add_assoc]
    rfl
  have run := r85
  refine ⟨u86,?_,⟨⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,?_⟩,p86⟩
  · simpa only [observe,currentLog,List.cons_append,List.nil_append] using run
  · change reg s 19 + 104 = _
    rw [q.conn]; rfl

def spareLog (p : Buffers) : List Event :=
  [⟨p.entry + 472, 4, []⟩]

theorem spareTarget (e : Loaded load a) {h : Prefix} {d : Controls} {id : Nat} {m : Bytes}
    (q : Planned a h d id m s) (p118 : At a s 472) :
    ∃ t, Runs a (spareLog a.b) s t ∧
      Destination a h d id m 160 t ∧ At a t 476 := by
  have c := q.base
  let u119 := op91028268 s
  have r118 := site118 e p118
  have p119 : At a u119 476 := by
    refine ⟨?_,p118.live,p118.frame⟩
    change s.pc + 4 = _
    rw [p118.pc,BitVec.add_assoc]
    rfl
  have run := r118
  refine ⟨u119,?_,⟨⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,?_⟩,p119⟩
  · simpa only [observe,spareLog,List.cons_append,List.nil_append] using run
  · change reg s 19 + 160 = _
    rw [q.conn]; rfl

end Quic.FrameNewCid.ARM64
