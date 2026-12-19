import Proofs.QuicTPWriteDeposit

namespace Quic.TPWrite.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.StreamFree.Registered (wordAt)
open Quic.Put24.Contract (Profile)
open EthLib.Networking.Quic (Varint)

structure Appended (p : Profile) (b : Buffers) (m t : Bytes) (off : Nat) (xs : List UInt8) : Prop where
  changed : packet b m t off xs
  stable : Stable p b t m
  keeps : Keeps p b m t
  room : wordAt t (field p b 16) = 17

variable {p : Profile} {b : Buffers} {m s t u : Bytes} {off : Nat} {xs ys : List UInt8}

theorem Appended.append (h : Appended p b m s off xs)
    (d : Appended p b s t (off+xs.length) ys) : Appended p b m t off (xs ++ ys) :=
  ⟨h.changed.append d.changed,h.stable.compose d.stable,h.keeps.trans d.keeps,d.room⟩

theorem Deposited.appended {key v : Varint} (h : Deposited p b m s key v (Quic.TPWrite.Registered.dest b off))
    (g : Geometry p b) (d : Served p b s t key v)
    (c : Copying p b t u off (field p b 40) (TPInt.encode key v) (TPInt.encode key v).length)
    (out : Quic.TPWrite.Registered.packet b s u off (TPInt.encode key v)) :
    Appended p b m u off (TPInt.encode key v) := by
  refine ⟨⟨out.1,fun j hj => ?_⟩,h.stable.compose ((d.stable g).compose c.stable),
    h.keeps.trans ((d.keeps g).trans (c.stack.keeps g)),?_⟩
  · rw [out.2 j hj,h.packet j hj]
  · rw [c.stack.word g (g.slot (by decide) (by decide)).read,
      d.fieldWord g (by decide) (by decide),h.available]

end Quic.TPWrite.Registered
