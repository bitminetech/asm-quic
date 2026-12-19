import Proofs.QuicTPWriteCopy

namespace Quic.TPWrite.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open EthLib.Networking.Quic (Varint)

def integerIndex (k : Fin 6) : Fin 8 := ⟨k.val, by omega⟩

theorem fin6 (k : Fin 6) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega

variable {p : Profile} {b : Buffers} {key v : Varint} {m t : Bytes} {off : Nat}

theorem Geometry.slotWord (g : Geometry p b) {i : Nat} (fit : i+8 ≤ 64) (al : i%8 = 0)
    {a : Address} (h : wordAt t (field p b i) = a) :
    Word p b t (field p b i) a := by
  have d := g.workFit fit (by decide) al
  exact ⟨.inr (.inr (.inr (Geometry.inStack d.1))),subvalid g.scratch d.1,d.2.2,h⟩

structure Reload (p : Profile) (b : Buffers) (t : Bytes) (key v : Varint) (off : Nat) : Prop where
  cursor : Word p b t (field p b 24) (dest b off)
  count : Word p b t (field p b 32) (BitVec.ofNat 64 (TPInt.encode key v).length)
  wire : FromBytes p b t (field p b 40) (TPInt.encode key v)

theorem Served.reload (h : Served p b m t key v) (g : Geometry p b)
    (saved : wordAt m (field p b 24) = dest b off) :
    Reload p b t key v off :=
  ⟨g.slotWord (by decide) (by decide)
      ((h.fieldWord g (i := 24) (by decide) (by decide)).trans saved),
    g.slotWord (by decide) (by decide) h.size,FromBytes.encoded g h⟩

end Quic.TPWrite.Registered
