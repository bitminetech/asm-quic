import Proofs.QuicShellSendDestination

namespace Quic.ShellUDP.Send
open Quic.ShellSend (request Packet)
open Quic.ShellSockaddr (nativeLength)
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.Baseline

variable {a : Profile} {p : Key} {d : Packet} {off : Nat}

theorem payloadRoom (g : Geometry .send a p) {n : Nat} (room : off+64+n ≤ p.extent) :
    inside p.part (plus p.list off+64) n := by
  change inside p.part (plus p.list off+BitVec.ofNat 64 64) n
  rw [plus_add]
  unfold inside
  rw [cursorNat g (by omega)]
  change p.list.toNat ≤ _ ∧ _ ≤ p.list.toNat+p.extent
  omega

theorem destRoom (g : Geometry .send a p) (off : Nat) (d : Packet) :
    inside (p.stack .send a) (buffers a p off).output (nativeLength d.peer.family) := by
  have h := outputRoom g off
  have lim : nativeLength d.peer.family ≤ 32 := by cases d.peer.family <;> decide
  exact ⟨h.1,Nat.le_trans (Nat.add_le_add_left lim _) h.2⟩

theorem arguments (g : Geometry .send a p) {mem : Reader} {fd : Word} {port : Port}
    (q : Args) (load : Address → BitVec 8) (small : d.payload.length < 2^31)
    (room : off+64+d.payload.length ≤ p.extent) (pk : PacketAt mem (plus p.list off) d)
    (same : ∀ v, p.part.Contains v → load v = mem.byteAt v)
    (out : reads load (buffers a p off).output (request (platform a) fd d).destination)
    (call : if platform a = .linux then
      port = .kernel ∧ q.number = (if a = .linuxX86 then 44 else 206)
      else port = .first)
    (handle : q.fd = fd) (data : q.data = plus p.list off+64)
    (length : q.length = BitVec.ofNat 64 d.payload.length)
    (flags : q.flags = ShellSend.flags (platform a))
    (dest : q.dest = (buffers a p off).output)
    (size : q.size = BitVec.ofNat 64 (nativeLength d.peer.family)) :
    Arguments a p port q load (.sendto off (request (platform a) fd d)) := by
  have fit := payloadRoom g room
  refine ⟨call,handle,data,length,small,flags,dest,?_,data.symm ▸ fit,?_,?_,?_⟩
  · rw [requestSize,size]
  · rw [dest,requestSize]
    exact destRoom g off d
  · intro i hi
    rw [data]
    exact (same _ (offset_in g.part fit hi)).trans (pk.payload i hi)
  · rw [dest]
    exact out

end Quic.ShellUDP.Send
