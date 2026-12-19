import Proofs.QuicTPReadCIDLeases

namespace Quic.TPRead.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (written)
open Quic.Equal (ByteMemory address)

variable {p : Profile} {b : Buffers} {v : Wire} {m t : Bytes} {src dst : ByteMemory}
    {d : Nat} {value : Address}

theorem cidSpill (g : Geometry p b) (fit : d+8 ≤ frame p)
    (after : stageOffset p ≤ d+44) (small : v.length ≤ 20)
    (data : Stores src (b.slot p) v)
    (fromBytes : ∀ x, src x = (m x.toNat).toBitVec)
    (toBytes : ∀ x, dst x = (t x.toNat).toBitVec)
    (store : t = written m (cell p b d) value) :
    Stores dst (b.slot p) v := by
  intro i hi
  have pos : (address (b.slot p) i).toNat = (b.slot p).toNat + i :=
    (g.slot_part (i := i) (n := 1) (by omega) (by omega)).2
  have bound := g.slot_nat
  rw [g.stage_nat] at bound
  have before : (address (b.slot p) i).toNat < (cell p b d).toNat := by
    rw [g.cellPos fit,pos];omega
  rw [toBytes,← data i hi,fromBytes,store]
  simp only [written,Quic.HeapAlloc.Write.apply,Nat.not_le_of_gt before,false_and,if_false]

end Quic.TPRead.Registered
