import Proofs.QuicPacketBuildHeaderBytes

namespace Quic.PacketBuild.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt written)
open Quic.StreamFrame.Registered (Placed)

def withLength (b : Buffers) (m : Bytes) (n gap : Nat) :=
  if gap = 0 then numbered b m
  else written (numbered b m) (b.packet+56) (BitVec.ofNat 64 (b.start+n))

structure Leading (p : Profile) (b : Buffers) (m t : Bytes) (slots : List (Nat × Address))
    (xs : List UInt8) (gap : Nat) : Prop where
  fit : b.start + (xs.length + gap) + 4 ≤ 1184
  written : ∃ v, Placed (withLength b m xs.length gap) v b.cursor xs ∧ Installed p b v t slots

variable {p : Profile} {b : Buffers} {m t u : Bytes} {slots : List (Nat × Address)}
    {xs : List UInt8} {gap i : Nat} {w : Address}

theorem Prefix.push (h : Prefix p b m t slots xs) (g : Geometry p b)
    (fit : i+8 ≤ frame p) (al : i%8 = 0)
    (fresh : ∀ d ∈ slots.map Prod.fst, i+8 ≤ d ∨ d+8 ≤ i)
    (store : u = Quic.StreamFree.Registered.written t (cell p b i) w) :
    Prefix p b m u ((i,w)::slots) xs := by
  obtain ⟨v,hv,bank⟩ := h.written
  exact ⟨h.fit,v,hv,bank.push g fit al fresh store⟩

theorem Prefix.short (h : Prefix p b m t slots (shortBytes b m)) (g : Geometry p b) :
    Leading p b m t slots (shortBytes b m) 0 := by
  refine ⟨?_,h.written⟩
  rw [shortBytes_size]
  have := g.start
  have := g.cid
  omega

theorem shortEnd (b : Buffers) (m : Bytes) :
    (destMove b 1).endAt b = b.atByte ((shortBytes b m).length+0) := by
  rw [shortBytes_size];rfl

end Quic.PacketBuild.Registered
