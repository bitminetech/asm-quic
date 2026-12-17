import Proofs.QuicStreamFreeARM64Cells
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

open Quic.HeapAlloc.Registered (offset_in)
variable {m out : Bytes} {v w : Address} {d n : Nat}

theorem call_target (e : Loaded load a) {edge : Edge} {target : Address}
    {callee : Load os.profile} (child : Child load callee target edge)
    (delta : Address) (eq : (linkMap os.profile).entry + delta = target) :
    (buffers a).entry + delta = callee.actualEntry := by
  have entry : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  rw [entry,load.entryIdentity,e.incoming.1,callee.entryIdentity,child.1,child.2.2,← eq]
  ac_rfl

theorem conn_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 52 + (-44804) = (buffers a).connEntry := by
  have h := call_target e e.link.conn (-44752) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc]
  exact h

theorem send_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 100 + (-46292) = (buffers a).heapEntry := by
  have h := call_target e e.link.send (-46192) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc]
  exact h

theorem receive_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 140 + (-46332) = (buffers a).heapEntry := by
  have h := call_target e e.link.receive (-46192) (by cases os <;> decide +kernel)
  have same : a.calls.receive.actualEntry = a.calls.send.actualEntry := e.link.heap true
  rw [same] at h
  rw [BitVec.add_assoc]
  exact h

theorem index_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 168 + (-44856) = (buffers a).indexEntry := by
  have h := call_target e e.link.index (-44688) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc]
  exact h

theorem slot_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 228 + (-44948) = (buffers a).slotEntry := by
  have h := call_target e e.link.slot (-44720) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc]
  exact h

theorem store_at (e : Loaded load a) (f : Framed a s)
    (ok : inside (buffers a).stateRegion v 8 ∨ inside ((buffers a).stackWrite os.profile) v 8)
    (store : t.mem = s.mem.write64 v w) :
    Framed a t ∧ bytes t.mem = written (bytes s.mem) v w := by
  have fit : v.toNat + 8 ≤ 2^64 :=
    ok.elim (fun x => subvalid e.geometry.stateValid x) (fun x => subvalid e.geometry.stackValidWrite x)
  exact ⟨Framed.word e f ok store, by rw [store]; exact store8_bytes _ _ _ fit⟩

theorem Control.stored (c : Control a m s) (e : Loaded load a)
    (fit : d + 8 ≤ (buffers a).extent) (bound : n < 2^64)
    (store : bytes t.mem = written (bytes s.mem) (ptr (buffers a) d) (BitVec.ofNat 64 n)) :
    View (buffers a) (bytes t.mem) ((Write.mk d 8 n).apply m) ∧
    Spill (saveBase (buffers a)) (saved a) (bytes t.mem) := by
  have result : Updated (buffers a) (bytes s.mem) (bytes t.mem) ((Write.mk d 8 n).apply m) :=
    store.symm ▸ c.view.modify e.geometry fit bound
  exact ⟨result.view,c.spill.keep (fun i hi => result.word e.geometry (spill_scope e i hi))⟩

theorem Control.released (c : Control a m s) (e : Loaded load a)
    (fit : d + 8 ≤ (buffers a).extent) (bound : n < 2^64) {off : Nat} (small : off < 2^64)
    (store : bytes t.mem = written (written (bytes s.mem) (ptr (buffers a) d) (BitVec.ofNat 64 n))
      (releaseCell (buffers a)) (BitVec.ofNat 64 off)) :
    View (buffers a) (bytes t.mem) ((Write.mk d 8 n).apply m) ∧
    Spill (saveBase (buffers a)) (saved a) (bytes t.mem) ∧
    readLE (bytes t.mem) (releaseCell (buffers a)).toNat 8 = off := by
  have result := c.view.modify e.geometry fit bound
  rw [store]
  exact ⟨result.view.stack e.geometry (releaseCell_fit e).read _,
    releaseCell_store e (c.spill.keep (fun i hi => result.word e.geometry (spill_scope e i hi))) _,
    wordWritten_nat small⟩

end Quic.StreamFree.ARM64
