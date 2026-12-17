import Proofs.QuicShellBindRegions

namespace Quic.ShellUDP.Bind
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.Put24.Contract (Profile)
open Quic.ShellSockaddr (portAt ipAt)
variable {a : Profile} {p : Key}

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

theorem plus_add (v : Address) (i j : Nat) :
    plus v i + BitVec.ofNat 64 j = plus v (i+j) := by
  simp only [plus,BitVec.ofNat_add,BitVec.add_assoc]

theorem inputRoom (p : Key) : inside p.request p.input 32 := ⟨Nat.le_refl _,Nat.le_refl _⟩

theorem requestSub (g : Geometry .bind a p) {i w : Nat} (fit : i+w ≤ 32) (pos : 0 < w) :
    inside p.request (plus p.input i) w :=
  HeapAlloc.Registered.inside_offset g.request fit pos

theorem peerBytes (g : Geometry .bind a p)
    {mem : Reader} {w : ShellBind.Input} {os : ShellSockaddr.OS}
    (pk : Inputs os mem p w) (load : Address → BitVec 8)
    (unchanged : ∀ v, p.request.Contains v → load v = mem.byteAt v) :
    ShellSockaddr.portAt load p.input = w.address.port ∧
    ShellSockaddr.ipAt load p.input = w.address.ip := by
  have eq (j : Nat) (lt : j < 32) :
      load (p.input + BitVec.ofNat 64 j) =
        mem.byteAt (p.input + BitVec.ofNat 64 j) :=
    unchanged _ (offset_in g.request (inputRoom p) lt)
  constructor
  · refine Eq.trans ?_ pk.portBytes
    change portAt load p.input = portAt mem.byteAt p.input
    have hi : load (p.input+9) = mem.byteAt (p.input+9) := eq 9 (by decide)
    have lo : load (p.input+8) = mem.byteAt (p.input+8) := eq 8 (by decide)
    rw [portAt,portAt,hi,lo]
  · refine Eq.trans ?_ pk.address
    change ipAt load p.input = ipAt mem.byteAt p.input
    unfold ipAt
    apply congrArg Vector.ofFn
    funext i
    apply congrArg UInt8.ofBitVec
    simpa only [BitVec.ofNat_add,BitVec.add_assoc] using eq (16+i.val) (by omega)

theorem encodeRange (g : Geometry .bind a p) (v : ShellSend.Peer) :
    p.localCode .bind a (resume a p (.encode v)) := by
  have fit : (transfer a (.encode v)).resume + 1 ≤ (p.body .bind a).size := by
    cases a <;> simp only [transfer,ordinal,Key.body] <;> decide
  have found := offset_in g.code (HeapAlloc.Registered.inside_offset g.code fit (by decide)) (show 0 < 1 by decide)
  exact .inl (by simpa [plus,Key.body,resume] using found)

end Quic.ShellUDP.Bind
