import Proofs.QuicConnFreeARM64Execute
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

variable {m : Bytes} {rx : Site} {off : Nat}

theorem park (c : Control a m s)
    (arg0 : reg s 0 = (buffers a).state) (arg1 : reg s 1 = releaseCell (buffers a))
    (offset : readLE (bytes s.mem) (releaseCell (buffers a)).toNat 8 = off)
    (ret : s.pc + 4 = (heapArgs (buffers a) rx).continuation)
    (dest : Address) (target : dest = (buffers a).heapEntry) :
    Parked a {s with regs := s.regs.write 30 (s.pc+4), pc := dest} rx off m :=
  ⟨⟨c.frame,offset,target,c.live,arg0,arg1,c.sp,ret⟩,c.view,c.spill,c.vector,c.thread,c.fpsr,
    c.reserved,c.state,c.conn⟩

open Quic.StreamFree.Registered (Child)

theorem call_target (e : Loaded load a) {edge : Edge} {target : Address}
    {callee : Load os.profile} (child : Child load callee target edge)
    (delta : Address) (eq : (linkMap os.profile).entry + delta = target) :
    (buffers a).entry + delta = callee.actualEntry := by
  have entry : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  rw [entry,load.entryIdentity,e.incoming.1,callee.entryIdentity,child.1,child.2.2,← eq]
  ac_rfl

theorem tls_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 56 + (-38728) = (buffers a).heapEntry := by
  have h := call_target e (e.link.heap .tls) (-38672) (by cases os <;> decide +kernel)
  rw [e.link.heap_target .tls] at h
  rw [BitVec.add_assoc]
  exact h

theorem history_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 100 + (-38772) = (buffers a).heapEntry := by
  have h := call_target e (e.link.heap .history) (-38672) (by cases os <;> decide +kernel)
  rw [e.link.heap_target .history] at h
  rw [BitVec.add_assoc]
  exact h

theorem ring_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 120 + (-38792) = (buffers a).heapEntry := by
  have h := call_target e (e.link.heap .ring) (-38672) (by cases os <;> decide +kernel)
  rw [e.link.heap_target .ring] at h
  rw [BitVec.add_assoc]
  exact h

theorem token_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 140 + (-38812) = (buffers a).heapEntry := by
  have h := call_target e (e.link.heap .token) (-38672) (by cases os <;> decide +kernel)
  rw [e.link.heap_target .token] at h
  rw [BitVec.add_assoc]
  exact h

theorem tx_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 168 + (-38840) = (buffers a).heapEntry := by
  have h := call_target e (e.link.heap .tx) (-38672) (by cases os <;> decide +kernel)
  rw [e.link.heap_target .tx] at h
  rw [BitVec.add_assoc]
  exact h

theorem rx_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 188 + (-38860) = (buffers a).heapEntry := by
  have h := call_target e (e.link.heap .rx) (-38672) (by cases os <;> decide +kernel)
  rw [e.link.heap_target .rx] at h
  rw [BitVec.add_assoc]
  exact h

theorem slot_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 240 + (-37440) = (buffers a).slotEntry := by
  have h := call_target e e.link.slot (-37200) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc]
  exact h

theorem stream_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 264 + (7256) = (buffers a).streamEntry := by
  have h := call_target e e.link.stream (7520) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc]
  exact h

variable {d n : Nat}

theorem Control.stored (c : Control a m s) (e : Loaded load a)
    (fit : d + 8 ≤ (buffers a).extent) (bound : n < 2^64)
    (store : bytes t.mem = written (bytes s.mem) (ptr (buffers a) d) (BitVec.ofNat 64 n)) :
    View (buffers a) (bytes t.mem) ((Write.mk d 8 n).apply m) ∧
    Spill (saveBase (buffers a)) (saved a) (bytes t.mem) := by
  have result : Updated (buffers a) (bytes s.mem) (bytes t.mem) ((Write.mk d 8 n).apply m) :=
    store.symm ▸ c.view.modify e.geometry fit bound
  exact ⟨result.view,c.spill.keep (fun i hi => result.word e.geometry (spill_scope e i hi))⟩

end Quic.ConnFree.ARM64
