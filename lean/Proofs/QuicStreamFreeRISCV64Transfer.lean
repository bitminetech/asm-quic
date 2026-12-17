import Proofs.QuicStreamFreeRISCV64Cells
import Expected.QuicStreamFreeRISCV64
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicStreamFreeRISCV64Fetch

noncomputable section
namespace Quic.StreamFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFree.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (offset_in)
variable {m out : Bytes} {v w : Address} {d n : Nat}
variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem call_target (e : Loaded load a) {edge : Edge} {target : Address}
    {callee : Load .linuxRV} (child : Child load callee target edge)
    (delta : Address) (eq : (linkMap .linuxRV).entry + delta = target) :
    (buffers a).entry + delta = callee.actualEntry := by
  have entry : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  rw [entry,load.entryIdentity,e.incoming.1,callee.entryIdentity,child.1,child.2.2,← eq]
  ac_rfl

theorem conn_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 44 + sign_extend (m := 64) (-37724 : BitVec 21) = (buffers a).connEntry := by
  have h := call_target e e.link.conn (-37680) (by decide +kernel)
  rw [BitVec.add_assoc]
  exact h

theorem send_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 78 + sign_extend (m := 64) (-39086 : BitVec 21) = (buffers a).heapEntry := by
  have h := call_target e e.link.send (-39008) (by decide +kernel)
  rw [BitVec.add_assoc]
  exact h

theorem receive_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 108 + sign_extend (m := 64) (-39116 : BitVec 21) = (buffers a).heapEntry := by
  have h := call_target e e.link.receive (-39008) (by decide +kernel)
  have same : a.calls.receive.actualEntry = a.calls.send.actualEntry := e.link.heap true
  rw [same] at h
  rw [BitVec.add_assoc]
  exact h

theorem index_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 128 + sign_extend (m := 64) (-37744 : BitVec 21) = (buffers a).indexEntry := by
  have h := call_target e e.link.index (-37616) (by decide +kernel)
  rw [BitVec.add_assoc]
  exact h

theorem slot_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 178 + sign_extend (m := 64) (-37826 : BitVec 21) = (buffers a).slotEntry := by
  have h := call_target e e.link.slot (-37648) (by decide +kernel)
  rw [BitVec.add_assoc]
  exact h

theorem store_at (e : Loaded load a) (f : Framed a s) (frame : CallFrame a t)
    (ok : canWrite (buffers a) v 8) {off : Nat}
    (store : t = storeStep load.actualEntry off s (a.physical v) 8 (w.setWidth (8*8))) :
    Framed a t ∧ bytes a t = written (bytes a s) v w := by
  have fit : v.toNat + 8 ≤ 2^64 :=
    ok.2.2.elim (fun x => subvalid e.geometry.stateValid x)
      (fun x => subvalid e.geometry.stackValidWrite x)
  have eq : bytes a t = written (bytes a s) v w := by
    rw [store]
    have run := store_bytes (s := stage load.actualEntry off s) e fit ok w
    change bytes a (patch (stage load.actualEntry off s) (a.physical v) 8 (w.setWidth 64)) = _
    rw [BitVec.setWidth_eq]
    exact run
  exact ⟨f.word frame ok eq,eq⟩

theorem HasWord.regKeep {s : RAMMachine} {k dst off : Nat} {v w base : Address}
    (h : HasWord s k w) (diff : xreg k ≠ xreg dst) :
    HasWord (regStep base off s dst v) k w :=
  regStep_keeps h diff (by unfold xreg; split <;> decide) (by unfold xreg; split <;> decide)

theorem HasWord.storeKeep {s : RAMMachine} {k off n : Nat} {w base p : Address} {data : BitVec (8*n)}
    (h : HasWord s k w) : HasWord (storeStep base off s p n data) k w :=
  store_keeps h (by unfold xreg; split <;> decide) (by unfold xreg; split <;> decide)

theorem Framed.mem (f : Framed a s) (frame : CallFrame a t) (ram : s.mem = t.mem) :
    Framed a t := by
  have eq := bytes_mem_congr (a := a) (s := s) (t := t) ram
  exact ⟨frame, by rw [← eq]; exact f.2⟩

theorem Control.stored (c : Control a m s) (e : Loaded load a)
    (fit : d + 8 ≤ (buffers a).extent) (bound : n < 2^64)
    (store : bytes a t = written (bytes a s) (ptr (buffers a) d) (BitVec.ofNat 64 n)) :
    View (buffers a) (bytes a t) ((Write.mk d 8 n).apply m) ∧
    Spill (saveBase (buffers a)) (saved a) (bytes a t) := by
  have result : Updated (buffers a) (bytes a s) (bytes a t) ((Write.mk d 8 n).apply m) :=
    store.symm ▸ c.view.modify e.geometry fit bound
  exact ⟨result.view,c.spill.keep (fun i hi => result.word e.geometry (spill_scope e i hi))⟩

theorem Control.released (c : Control a m s) (e : Loaded load a)
    (fit : d + 8 ≤ (buffers a).extent) (bound : n < 2^64) {off : Nat} (small : off < 2^64)
    (store : bytes a t = written (written (bytes a s) (ptr (buffers a) d) (BitVec.ofNat 64 n))
      (releaseCell (buffers a)) (BitVec.ofNat 64 off)) :
    View (buffers a) (bytes a t) ((Write.mk d 8 n).apply m) ∧
    Spill (saveBase (buffers a)) (saved a) (bytes a t) ∧
    readLE (bytes a t) (releaseCell (buffers a)).toNat 8 = off := by
  have result := c.view.modify e.geometry fit bound
  rw [store]
  exact ⟨result.view.stack e.geometry (releaseCell_fit e).read _,
    releaseCell_store e (c.spill.keep (fun i hi => result.word e.geometry (spill_scope e i hi))) _,
    wordWritten_nat small⟩

end Quic.StreamFree.RISCV64
