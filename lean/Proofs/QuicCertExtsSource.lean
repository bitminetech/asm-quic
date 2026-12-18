import Proofs.QuicCertExtsSaving
import Proofs.QuicStreamDropRxWords

namespace Quic.CertExts.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat inside_offset offset_in)
open Quic.StreamFree.Registered (wordAt)
open Quic.StreamDropRx (readLE_agree)

variable {p : Profile} {b : Buffers} {m orig : Bytes} {x : Input} {n i j : Nat}

theorem View.read (h : View b m orig) (g : Geometry p b) {d : Nat} (fit : d+8 ≤ 16) :
    wordAt m (b.span + BitVec.ofNat 64 d) = BitVec.ofNat 64 (readLE orig (b.span.toNat + d) 8) := by
  have off : (b.span + BitVec.ofNat 64 d).toNat = b.span.toNat + d :=
    offset_nat g.event (d := d) (w := 8) fit (by decide)
  rw [wordAt,off]
  apply congrArg (BitVec.ofNat 64)
  apply readLE_agree
  intro i hi
  have room : d+i+1 ≤ b.input.size := by change d+i+1 ≤ 16; omega
  have v : b.input.Contains (b.input.base + BitVec.ofNat 64 (d+i)) := by
    unfold Region.Contains
    rw [offset_nat g.event room (by decide)]
    omega
  have z := h _ (.inl v)
  rw [offset_nat g.event room (by decide),← Nat.add_assoc] at z
  exact z


theorem View.header (h : View b m orig) (g : Geometry p b) (src : Source b orig x) :
    wordAt m b.span = BitVec.ofNat 64 x.size ∧
    wordAt m (b.span+8) = BitVec.ofNat 64 b.start := by
  have count := h.read g (d := 0) (by decide)
  have first := h.read g (d := 8) (by decide)
  change wordAt m (b.span+0#64) = BitVec.ofNat 64 (readLE orig b.span.toNat 8) at count
  rw [BitVec.add_zero,src.count] at count
  rw [src.first] at first
  exact ⟨count,first⟩

/-- Each parser cursor borrows the enclosing certificate bytes. -/
structure Window (b : Buffers) (orig : Bytes) (off : Nat) (v : ByteArray) : Prop where
  within : Within b off v.size
  bytes : ∀ j (h : j < v.size), orig (b.base.toNat + off + j) = v[j]

theorem Source.borrow (src : Source b orig x) : Window b orig b.start x :=
  ⟨⟨src.fits,src.stopFits⟩,src.bytes⟩

theorem Window.cut (w : Window b orig n x) (lo : i ≤ j) (hi : j ≤ x.size) :
    Window b orig (n+i) (x.extract i j) := by
  refine ⟨w.within.segment ?_,?_⟩
  · rw [ByteArray.size_extract,Nat.min_eq_left hi]
    omega
  · intro k hk
    rw [ByteArray.getElem_extract,← Nat.add_assoc b.base.toNat n,Nat.add_assoc _ i k]
    exact w.bytes _ _

theorem Window.suffix (w : Window b orig n x) (hi : i ≤ x.size) :
    Window b orig (n+i) (x.extract i x.size) := w.cut hi (Nat.le_refl _)

theorem Window.atByte (w : Window b orig n x) (g : Geometry p b) (view : View b m orig)
    (hi : i < x.size) :
    m (b.base.toNat + n + i) = x[i] := by
  have fit : n+i+1 ≤ b.window.size := by
    have := w.within.fits
    change n+i+1 ≤ b.extent
    omega
  have atIndex := offset_nat g.window (d := n+i) (w := 1) fit (by decide)
  have hit : b.window.Contains (b.base + BitVec.ofNat 64 (n+i)) := by
    change b.window.Contains (b.window.base + BitVec.ofNat 64 (n+i))
    unfold Region.Contains
    rw [atIndex]
    omega
  have eq := view _ (.inr hit)
  change (b.base + BitVec.ofNat 64 (n+i)).toNat = b.base.toNat + (n+i) at atIndex
  rw [atIndex,← Nat.add_assoc] at eq
  exact eq.trans (w.bytes i hi)

end Quic.CertExts.Registered
