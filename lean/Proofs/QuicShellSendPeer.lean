import Proofs.QuicShellSendRegions

namespace Quic.ShellUDP.Send
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.Put24.Contract (Profile)
open Quic.ShellSend (Packet)
open Quic.ShellSockaddr (portAt ipAt)
variable {a : Profile} {p : Key} {off : Nat} {d : Packet}

theorem peerBytes (g : Geometry .send a p) (room : off + 64 ≤ p.extent)
    {mem : Reader} (pk : PacketAt mem (plus p.list off) d) (load : Address → BitVec 8)
    (unchanged : ∀ v, p.part.Contains v → load v = mem.byteAt v) :
    portAt load (buffers a p off).input = d.peer.port ∧
    ipAt load (buffers a p off).input = d.peer.ip := by
  have eq (j : Nat) (lt : j < 32) :
      load ((buffers a p off).input + BitVec.ofNat 64 j) =
        mem.byteAt ((buffers a p off).input + BitVec.ofNat 64 j) :=
    unchanged _ (offset_in g.part (inputRoom g room) lt)
  constructor
  · refine Eq.trans ?_ pk.portBytes
    change portAt load (buffers a p off).input = portAt mem.byteAt (buffers a p off).input
    have hi : load ((buffers a p off).input+9) = mem.byteAt ((buffers a p off).input+9) := eq 9 (by decide)
    have lo : load ((buffers a p off).input+8) = mem.byteAt ((buffers a p off).input+8) := eq 8 (by decide)
    rw [portAt,portAt,hi,lo]
  · refine Eq.trans ?_ pk.address
    change ipAt load (buffers a p off).input = ipAt mem.byteAt (buffers a p off).input
    unfold ipAt
    apply congrArg Vector.ofFn
    funext i
    apply congrArg UInt8.ofBitVec
    simpa only [BitVec.ofNat_add,BitVec.add_assoc] using eq (16+i.val) (by omega)

theorem socketPosition {w : ShellSend.Input} {mem : Reader}
    (input : Inputs (platform a) mem p w) {fd : Word} (hit : w.sockets[d.socket.toNat]? = some fd) :
    d.socket.toNat < 4 ∧ mem.word (plus p.arg (16+40*d.socket.toNat)) = some fd := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hit
  exact ⟨Nat.lt_of_lt_of_le lt input.valid.1,(input.handles _ lt).trans (congrArg some eq)⟩

end Quic.ShellUDP.Send
