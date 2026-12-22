import Proofs.QuicExpandLabelRISCV64Live
noncomputable section
namespace Quic.ExpandLabel.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.ExpandLabel.Registered
open Quic.HkdfExtract (within atByte Stack Delta inside)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {tag next v x y src : Address}

variable {d : BitVec (8*n)}

theorem Keep.emit (h : Keep tag p src s z t off k) (e : Entry p base s perm)
    (span : ReadSpan p s src off len) (fit : k+n ≤ len)
    (ok : writeAt p s (cursor (stack s) (off+k)) n)
    (_atPos : At p base s t pc)
    (written : ∀ j < n, (view p (store p t next (cursor (stack s) (off+k)) n d)).byteAt
        (offset (cursor (stack s) (off+k)) j) = (view p t).byteAt (offset (offset src k) j)) :
    Keep tag p src s z (store p t next (cursor (stack s) (off+k)) n d) off (k+n) := by
  have bound := span.count
  have frame (a : Address) (sep : ∀ i < n, a ≠ cursor (stack s) (off+(k+ i))) :
      (view p (store p t next (cursor (stack s) (off+k)) n d)).byteAt a = (view p t).byteAt a := by
    apply outside e ok
    intro i hi
    unfold cursor
    rw [offsetPlus,Nat.add_assoc]
    exact sep i hi
  refine ⟨h.held.withSlots ?_,?_,?_,?_⟩
  · intro i hi
    refine Eq.trans ?_ (h.held.slots i hi)
    apply mapped_agrees
    intro j hj
    exact frame _ fun l hl => span.slots i hi j hj _ (by omega)
  · refine Eq.trans ?_ h.last
    apply mapped_agrees
    intro j hj
    exact frame _ fun l hl => span.last j hj _ (by omega)
  · intro a sep
    exact (frame _ fun l hl => sep _ (by omega)).trans (h.changed a fun l hl => sep _ (by omega))
  intro j hj
  by_cases before : j < k
  · refine (frame _ ?_).trans (h.filled j before)
    intro i hi eq
    unfold cursor at eq
    rw [← offsetPlus,← offsetPlus] at eq
    have := offsetInj (by omega) (by omega) eq
    omega
  · have eq := written (j-k) (by omega)
    unfold cursor at eq ⊢
    rw [offsetPlus,offsetPlus,show off+k+(j-k) = off+j by omega,show k+(j-k) = j by omega] at eq
    exact eq.trans (h.changed _ fun i hi => span.apart j (by omega) i (by omega))

theorem Live.emit (_h : Live tag p base src s z t pc off m k)
    (pos : At p base s (store p t next (cursor (stack s) (off+k)) n d) pc2)
    (keep : Keep tag p src s z (store p t next (cursor (stack s) (off+k)) n d) off (k+n)) :
    Live tag p base src s z (store p t next (cursor (stack s) (off+k)) n d) pc2 off m (k+n) :=
  ⟨pos,keep⟩

end Quic.ExpandLabel.RISCV64
