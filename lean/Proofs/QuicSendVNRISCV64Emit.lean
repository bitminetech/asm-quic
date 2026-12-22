import Proofs.QuicSendVNRISCV64Live
noncomputable section
namespace Quic.SendVN.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.SendVN.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}

variable {d : BitVec (8*n)}

theorem Keep.emit (h : Keep p src s z t off k) (e : Entry p base s perm)
    (span : ReadSpan p s src off len) (fit : k+n ≤ len)
    (ok : writeAt p s (cursor (data p s) (off+k)) n)
    (atPos : At p base s t pc)
    (written : ∀ j < n, (view p (store p t next (cursor (data p s) (off+k)) n d)).byteAt
        (offset (cursor (data p s) (off+k)) j) = (view p t).byteAt (offset (offset src k) j)) :
    Keep p src s z (store p t next (cursor (data p s) (off+k)) n d) off (k+n) := by
  have sl := span.slot
  have lim := span.toSpan.length
  have sz : off+k+n ≤ (data p s).size := by omega
  have start := span.position
  have change := queueChange (t:=t) (next:=next) (d:=d) e sl sz ok
  refine ⟨h.held.write e sl sz ok,(queueSaved e sl sz ok (by decide : 15 < 20)).trans h.last,?_,?_⟩
  · intro a ha sep
    refine (change a ha ?_).trans (h.changed a ha ?_)
    · unfold Outside cursor at sep
      unfold Outside
      by_cases pos : 0 < n
      · rw [sl.atNat start] at sep
        rw [sl.atNat (by omega)]
        omega
      · omega
    · unfold Outside at sep ⊢;omega
  · intro j hj
    by_cases before : j < k
    · exact (change _ (sl.bytes.get (off+j) (by omega)).1
        (sl.disjoint (by omega) sz (.inl (by omega)))).trans (h.filled j before)
    · have eq := written (j-k) (by omega)
      unfold cursor at eq ⊢
      rw [plus,plus,show off+k+(j-k) = off+j by omega,show k+(j-k) = j by omega] at eq
      exact eq.trans (atPos.clearRead e (span.source.get j (by omega)).1)

theorem Live.emit (_h : Live p base src s z t pc off m k)
    (pos : At p base s (store p t next (cursor (data p s) (off+k)) n d) pc2)
    (keep : Keep p src s z (store p t next (cursor (data p s) (off+k)) n d) off (k+n)) :
    Live p base src s z (store p t next (cursor (data p s) (off+k)) n d) pc2 off m (k+n) :=
  ⟨pos,keep⟩

end Quic.SendVN.RISCV64
