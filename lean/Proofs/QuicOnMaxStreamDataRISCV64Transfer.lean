import Proofs.QuicOnMaxStreamDataRISCV64Control
import Proofs.QuicOnMaxStreamDataSaving

noncomputable section
namespace Quic.OnMaxStreamData.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnMaxStreamData.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (offset_in)
variable {m out : Bytes} {v w : Address} {d n : Nat}
variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem store_at (e : Loaded load a) (f : Framed a s) (frame : CallFrame a t)
    (ok : canWrite (buffers a) v 8) {off : Nat}
    (store : t = storeStep load.actualEntry off s (a.physical v) 8 (w.setWidth (8*8))) :
    Framed a t ∧ bytes a t = written (bytes a s) v w := by
  have fit : v.toNat + 8 ≤ 2^64 :=
    ok.2.2.elim (fun x => subvalid (e.geometry.valid _ (by simp)) x) (fun rest =>
      rest.elim (fun x => subvalid e.geometry.state x) (fun x => subvalid e.geometry.scratch x))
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

end Quic.OnMaxStreamData.RISCV64
