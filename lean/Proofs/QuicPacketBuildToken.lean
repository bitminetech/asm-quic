import Proofs.QuicPacketBuildSized
import Proofs.QuicPacketBuildLeading

namespace Quic.PacketBuild.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)

variable {b : Buffers} {w : Word} {p : Profile} {m t : Bytes}
    {slots : List (Nat × Address)} {xs : List UInt8} {i : Nat} {x : Address}

theorem Inputs.retryZero (h : Inputs b w) :
    BitVec.ofNat 64 (retryCount b) = 0 ↔ retryCount b = 0 := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h.retryBound];rfl

theorem Prefix.drop (h : Prefix p b m t ((i,x)::slots) xs) :
    Prefix p b m t slots xs := by
  obtain ⟨v,hv,bank⟩ := h.written
  exact ⟨h.fit,v,hv,bank.drop⟩

theorem initialEmpty (z : retryCount b = 0) (m : Bytes) :
    initialBytes b m = sizedBytes b m := by
  have nil : (tokenMove b).data m = [] := List.eq_nil_of_length_eq_zero
    (by rw [Transfer.length];exact z)
  rw [initialBytes,nil,List.append_nil]

theorem initialEnd (b : Buffers) (m : Bytes) :
    (tokenMove b).endAt b = b.atByte (initialBytes b m).length := by
  rw [initialBytes_size];rfl

end Quic.PacketBuild.Registered
