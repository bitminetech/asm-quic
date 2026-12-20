import Expected.QuicOnClientHelloAddressing
import Proofs.QuicOnClientHelloSuiteRef

namespace Quic.OnClientHello.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.TPRead (Wire)

variable {b : Buffers} {m : Bytes} {cur last : Address} {xs ys : Wire} {n : Nat}

theorem Span.candidate (h : Span b m cur xs) (room : b.lengthRoom) (size : n < 65536) :
    (cur + BitVec.ofNat 64 n).toNat = cur.toNat + n := by
  have := h.last
  unfold Buffers.lengthRoom at room
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n < 2^64 by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem Span.pastEnd (h : Span b m cur xs) (room : b.lengthRoom) (size : n < 65536) :
    b.stop.toNat < (cur + BitVec.ofNat 64 n).toNat ↔ xs.length < n := by
  rw [h.candidate room size,← h.last]
  omega

/-- A list occupies only a prefix of the remaining message. The suffix
    remains available after the loop. -/
structure Window (b : Buffers) (m : Bytes) (cur last : Address) (xs ys : Wire) : Prop where
  span : Span b m cur (xs ++ ys)
  extent : cur.toNat + xs.length = last.toNat

theorem Span.takeWindow (h : Span b m cur xs) (fit : n ≤ xs.length) :
    Window b m cur (cur + BitVec.ofNat 64 n) (xs.take n) (xs.drop n) := by
  have := h.last
  refine ⟨by simpa using h,?_⟩
  rw [List.length_take,Nat.min_eq_left fit,BitVec.toNat_add,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show n < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]

theorem Window.done (w : Window b m cur last xs ys) :
    last.toNat ≤ cur.toNat ↔ xs = [] := by
  have := w.extent
  rw [← List.length_eq_zero_iff]
  omega

theorem Window.remaining (w : Window b m cur last xs ys) :
    (last-cur).toNat = xs.length := by
  have := w.extent
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
  omega

theorem Window.empty (w : Window b m cur last [] ys) : Span b m last ys := by
  have eq : cur = last := BitVec.eq_of_toNat_eq (by simpa using w.extent)
  simpa [eq] using w.span

theorem Window.moveWord {hi lo : UInt8} {p} {t : Bytes}
    (w : Window b m cur last (hi::lo::xs) ys) (g : Geometry p b)
    (change : DecoderChange p b m t) : Window b t (cur+2) last xs ys := by
  have := w.extent
  simp only [List.length_cons] at this
  refine ⟨Span.moveWord (xs := xs ++ ys) w.span g change,?_⟩
  rw [BitVec.toNat_add,show (2 : Address).toNat = 2 by rfl,Nat.mod_eq_of_lt (by omega)]
  omega

end Quic.OnClientHello.Registered
