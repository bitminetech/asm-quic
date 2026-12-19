import Proofs.QuicTPWriteLimitBytes
import Proofs.QuicTPWriteScope

namespace Quic.TPWrite.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt)

variable {p : Profile} {b : Buffers} {m s t : Bytes} {xs ys : List UInt8} {r : Address}

theorem dest_inc (b : Buffers) (i : Nat) : dest b i + 1 = dest b (i+1) :=
  dest_add b i 1

theorem Geometry.writePacket (g : Geometry p b) {i : Nat} (ok : i < 88) :
    writes p b (dest b i) 1 :=
  .inr (.inl ⟨(g.packetByte ok).1,(g.packetByte ok).2⟩)

theorem Appended.more (h : Appended p b m s 0 xs) (g : Geometry p b)
    (out : packet b s t xs.length ys) (steady : Stable p b t s) (stack : StackSame p b s t) :
    Appended p b m t 0 (xs ++ ys) := by
  apply h.append
  rw [Nat.zero_add]
  exact ⟨out,steady,stack.keeps g,
    (stack.word g (g.slot (by decide) (by decide)).read).trans h.room⟩

theorem Appended.byte (h : Appended p b m s 0 xs) (g : Geometry p b)
    {v : UInt8} (ok : xs.length < 88) (store : ByteWrite s t (dest b xs.length) v) :
    Appended p b m t 0 (xs ++ [v]) :=
  h.more g (store.packet g ok) (store.stable g ok) (store.stack g ok)

theorem Appended.copy (h : Appended p b m s 0 xs) (g : Geometry p b)
    (out : Copying p b s t xs.length r ys ys.length) :
    Appended p b m t 0 (xs ++ ys) :=
  h.more g out.done out.stable out.stack

end Quic.TPWrite.Registered
