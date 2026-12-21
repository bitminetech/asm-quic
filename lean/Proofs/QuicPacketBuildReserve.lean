import Proofs.QuicPacketBuildToken

namespace Quic.PacketBuild.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (submem)
open Quic.StreamRead (address)

variable {b : Buffers} {p : Profile} {m t u : Bytes}
    {slots : List (Nat × Address)} {xs : List UInt8}

theorem lengthOffset (b : Buffers) (n : Nat) :
    b.atByte n - b.output = BitVec.ofNat 64 (b.start+n) := by
  rw [byteAddr,address,BitVec.add_comm,BitVec.add_sub_cancel]

theorem skipLength (b : Buffers) (n : Nat) :
    b.atByte n + 2 = b.atByte (n+2) := atByte_add b n 2

theorem Geometry.longFit (g : Geometry p b) (m : Bytes) :
    b.start+((longBytes b m).length+2)+4 ≤ 1184 := by
  rw [longBytes_size]
  have := g.start
  have := g.cid
  omega

theorem Geometry.initialFit (g : Geometry p b) (m : Bytes) (ok : retryCount b ≤ retryBudget b) :
    b.start+((initialBytes b m).length+2)+4 ≤ 1184 := by
  rw [initialBytes_size,sizedPos,retryWidth ok]
  have := g.start
  have := g.cid
  unfold retryBudget at ok
  split <;> omega

theorem Prefix.reserve (h : Prefix p b m t slots xs) (g : Geometry p b)
    (fit : b.start+(xs.length+2)+4 ≤ 1184)
    (store : u = Quic.StreamFree.Registered.written t (b.packet+56) (BitVec.ofNat 64 (b.start+xs.length))) :
    Leading p b m u slots xs 2 := by
  obtain ⟨v,hv,bank⟩ := h.written
  have hit := g.packetWord (i := 56) (by decide)
  refine ⟨fit,_,?_,bank.packetStore g hit store⟩
  constructor
  · intro i hi
    have miss : ¬ ((b.packet+56).toNat ≤ (address b.cursor i).toNat ∧
        (address b.cursor i).toNat < (b.packet+56).toNat+8) :=
      fun z => g.recordWire _ (submem hit z) (g.atByteHit (n := i) (by omega))
    simp only [Quic.StreamFree.Registered.written,Quic.HeapAlloc.Write.apply,hv.data i hi]
    exact if_neg miss
  · intro a ha
    change Quic.StreamFree.Registered.written v _ _ a.toNat = Quic.StreamFree.Registered.written (numbered b m) _ _ a.toNat
    simp only [Quic.StreamFree.Registered.written,Quic.HeapAlloc.Write.apply,hv.kept a ha]
    rfl

end Quic.PacketBuild.Registered
