import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidX86Activate

namespace Quic.FrameNewCid.X86_64

open X86
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)
open Quic.Vget.X86_64 (carry)

structure Destination (a : Invocation os) (h : Prefix) (d : Controls) (id : Nat) (m : Bytes)
    (off : Nat) (s : Cpu) : Prop where
  plan : Planned a h d id m s
  dst : s.regs.rdi = slotBase a.b + BitVec.ofNat 64 off

def currentLog (p : Buffers) : List Event :=
  [⟨p.entry + 358, 4, []⟩]

theorem currentTarget (e : Loaded load a) {h : Prefix} {d : Controls} {id : Nat} {m : Bytes}
    (q : Planned a h d id m s) (p92 : At a s 358) :
    ∃ t, Runs a (currentLog a.b) s t ∧
      Destination a h d id m 104 t ∧ At a t 362 := by
  have c := q.base
  let u93 := op488d7b68 s
  have r92 := site92 e p92
  have p93 : At a u93 362 := by
    refine ⟨?_,p92.live,p92.frame⟩
    change s.rip + 4 = _
    rw [p92.pc,BitVec.add_assoc]
    rfl
  have run := r92
  refine ⟨u93,?_,⟨⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,?_⟩,p93⟩
  · simpa only [observe,currentLog,List.cons_append,List.nil_append,p92.pc] using run
  · change s.regs.rbx + 104 = _
    rw [q.conn]; rfl

def spareLog (p : Buffers) : List Event :=
  [⟨p.entry + 520, 7, []⟩]

theorem spareTarget (e : Loaded load a) {h : Prefix} {d : Controls} {id : Nat} {m : Bytes}
    (q : Planned a h d id m s) (p131 : At a s 520) :
    ∃ t, Runs a (spareLog a.b) s t ∧
      Destination a h d id m 160 t ∧ At a t 527 := by
  have c := q.base
  let u132 := op488dbba0000000 s
  have r131 := site131 e p131
  have p132 : At a u132 527 := by
    refine ⟨?_,p131.live,p131.frame⟩
    change s.rip + 7 = _
    rw [p131.pc,BitVec.add_assoc]
    rfl
  have run := r131
  refine ⟨u132,?_,⟨⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,?_⟩,p132⟩
  · simpa only [observe,spareLog,List.cons_append,List.nil_append,p131.pc] using run
  · change s.regs.rbx + 160 = _
    rw [q.conn]; rfl

end Quic.FrameNewCid.X86_64
