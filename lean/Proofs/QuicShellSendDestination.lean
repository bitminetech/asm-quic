import Proofs.QuicShellSendPeer

namespace Quic.ShellUDP.Send
open Quic.ShellSockaddr (OS Family nativeLength nativeAddress nativeHeader expectedBytes)
open Quic.ShellSend (Packet request)
open Quic.Baseline
open Quic.Put24.Contract (Profile)

theorem nativeBytes (os : OS) (f : Family) (port : BitVec 16) (ip : Vector UInt8 16) :
    (nativeAddress os f port ip).length = 32 := by
  have head : (nativeHeader os f).length = 2 := by cases os <;> cases f <;> decide +kernel
  have bytes (n : Nat) (v : Vector UInt8 n) : v.toArray.toList.length = n := by simp
  cases f <;> simp only [nativeAddress,List.length_append,List.length_take,
    List.length_replicate,head,bytes] <;> decide

theorem requestSize (os : OS) (fd : Word) (d : Packet) :
    (request os fd d).destination.length = nativeLength d.peer.family := by
  simp only [request,List.length_take,nativeBytes]
  cases d.peer.family <;> rfl

theorem destination {a : Profile} {p : Key} {off : Nat} {d : Packet} {mem : Reader}
    (g : Geometry .send a p) (room : off+64 ≤ p.extent) (pk : PacketAt mem (plus p.list off) d)
    (os : OS) (fd : Word) (before after : Address → BitVec 8) (addr : Address)
    (same : ∀ v, p.part.Contains v → before v = mem.byteAt v)
    (written : ∀ i : Fin 32, after (addr + BitVec.ofNat 64 i.val) =
      ((expectedBytes os d.peer.family (buffers a p off) before)[i.val]?.getD 0).toBitVec) :
    reads after addr (request os fd d).destination := by
  obtain ⟨port,ip⟩ := peerBytes g room pk before same
  simp only [expectedBytes,port,ip] at written
  intro i hi
  have small : i < 32 := by
    rw [requestSize] at hi
    cases eq : d.peer.family <;> rw [eq] at hi <;> simp [nativeLength] at hi <;> omega
  have eq := written ⟨i,small⟩
  simp only [request,List.getElem_take]
  rw [List.getElem?_eq_getElem (by rw [nativeBytes];exact small)] at eq
  exact eq

end Quic.ShellUDP.Send
