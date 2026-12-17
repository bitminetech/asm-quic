import Proofs.QuicShellBindPeer

namespace Quic.ShellUDP.Bind
open Quic.ShellSockaddr (OS Family nativeLength nativeAddress nativeHeader expectedBytes)
open Quic.ShellSend (Peer)
open Quic.Baseline
open Quic.Put24.Contract (Profile)

theorem nativeBytes (os : OS) (f : Family) (port : BitVec 16) (ip : Vector UInt8 16) :
    (nativeAddress os f port ip).length = 32 := by
  have head : (nativeHeader os f).length = 2 := by cases os <;> cases f <;> decide +kernel
  have bytes (n : Nat) (v : Vector UInt8 n) : v.toArray.toList.length = n := by simp
  cases f <;> simp only [nativeAddress,List.length_append,List.length_take,
    List.length_replicate,head,bytes] <;> decide

def requestData (os : OS) (v : Peer) :=
  (nativeAddress os v.family v.port v.ip).take (nativeLength v.family)

theorem requestSize (os : OS) (v : Peer) :
    (requestData os v).length = nativeLength v.family := by
  simp only [requestData,List.length_take,nativeBytes]
  cases v.family <;> rfl

theorem encodedBytes {a : Profile} {p : Key} {w : ShellBind.Input} {mem : Reader} {sys : OS}
    (g : Geometry .bind a p) (pk : Inputs sys mem p w)
    (os : OS) (before after : Address → BitVec 8) (addr : Address)
    (same : ∀ v, p.request.Contains v → before v = mem.byteAt v)
    (written : ∀ i : Fin 32, after (addr + BitVec.ofNat 64 i.val) =
      ((expectedBytes os w.address.family (encodeBuffers a p) before)[i.val]?.getD 0).toBitVec) :
    reads after addr (requestData os w.address) := by
  obtain ⟨port,ip⟩ := peerBytes g pk before same
  simp only [expectedBytes,encodeBuffers,port,ip] at written
  intro i hi
  have small : i < 32 := by
    rw [requestSize] at hi
    cases eq : w.address.family <;> rw [eq] at hi <;> simp [nativeLength] at hi <;> omega
  have eq := written ⟨i,small⟩
  simp only [requestData,List.getElem_take]
  rw [List.getElem?_eq_getElem (by rw [nativeBytes];exact small)] at eq
  exact eq

end Quic.ShellUDP.Bind
