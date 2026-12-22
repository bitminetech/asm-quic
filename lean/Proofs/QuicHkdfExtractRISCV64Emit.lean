import Proofs.QuicHkdfExtractRISCV64Live
noncomputable section
namespace Quic.HkdfExtract.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.HkdfExtract.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}

variable {d : BitVec (8*n)}

theorem Keep.emit (h : Keep p src s z t off k) (e : Entry p base s perm)
    (span : ReadSpan p s src off len) (fit : k+n ≤ len)
    (ok : writeAt p s (cursor (stack s) (off+k)) n)
    (_atPos : At p base s t pc)
    (written : ∀ j < n, (view p (store p t next (cursor (stack s) (off+k)) n d)).byteAt
        (offset (cursor (stack s) (off+k)) j) = (view p t).byteAt (offset (offset src k) j)) :
    Keep p src s z (store p t next (cursor (stack s) (off+k)) n d) off (k+n) := by
  have hi := span.length
  have lo := span.start
  have lenBound := span.count
  have w := ok.1
  have dn : 0 < n := by omega
  have delta := storeDelta (i:=off+k) (t:=t) (next:=next) (d:=d) e ok (by omega) (by omega)
  refine ⟨h.held.write e ok (by omega) (by omega) (by omega),?_,
    h.changed.trans (delta.widen (floor e) (by omega) (by omega) (by omega)),?_⟩
  · refine Eq.trans ?_ h.last
    apply mapped_agrees
    intro j hj
    change (view _ _).byteAt (offset (stack s) 392 + BitVec.ofNat 64 j) =
      (view _ _).byteAt (offset (stack s) 392 + BitVec.ofNat 64 j)
    rw [addOffset]
    exact delta.kept (floor e) (by omega) (by omega) (by omega)
  intro j hj
  by_cases before : j < k
  · exact (delta.kept (k:=off+j) (floor e) (by omega) (by omega) (by omega)).trans (h.filled j before)
  · have eq := written (j-k) (by omega)
    unfold cursor at eq ⊢
    rw [offsetPlus,offsetPlus,show off+k+(j-k) = off+j by omega,show k+(j-k) = j by omega] at eq
    exact eq.trans (h.held.same _ (span.source j (by omega)))

theorem Live.emit (_h : Live p base src s z t pc off m k)
    (pos : At p base s (store p t next (cursor (stack s) (off+k)) n d) pc2)
    (keep : Keep p src s z (store p t next (cursor (stack s) (off+k)) n d) off (k+n)) :
    Live p base src s z (store p t next (cursor (stack s) (off+k)) n d) pc2 off m (k+n) :=
  ⟨pos,keep⟩

end Quic.HkdfExtract.RISCV64
