import Proofs.QuicShellSendFlow

namespace Quic.ShellUDP.Send
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.ShellSend (Input Row Packet occupied)
variable {a : Profile} {p : Key} {w : Input} {mem : Reader}

theorem Inputs.bound (h : Inputs (platform a) mem p w) : stop w ≤ p.extent :=
  h.valid.2.2.2.2.2.1

theorem Inputs.minimum (h : Inputs (platform a) mem p w) : 24 ≤ p.extent := by
  have := h.valid.2.2.2.1
  have := h.bound
  unfold stop at *
  omega

theorem cursorNat (g : Geometry .send a p) {off : Nat} (room : off ≤ p.extent) :
    (plus p.list off).toNat = p.list.toNat + off := by
  have lim := g.endPtr
  unfold plus
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2^64 by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem Inputs.before (h : Inputs (platform a) mem p w) (g : Geometry .send a p)
    {off : Nat} (lt : off < stop w) : plus p.list off < plus p.list (stop w) := by
  change (plus p.list off).toNat < (plus p.list (stop w)).toNat
  rw [cursorNat g (Nat.le_trans (Nat.le_of_lt lt) h.bound), cursorNat g h.bound]
  omega

theorem Inputs.present (h : Inputs (platform a) mem p w) (d : Packet) :
    d.socket < BitVec.ofNat 64 w.sockets.length ↔ d.socket.toNat < w.sockets.length := by
  have := h.valid.1
  change d.socket.toNat < (BitVec.ofNat 64 w.sockets.length).toNat ↔ _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem plus_add (v : Address) (i j : Nat) :
    plus v i + BitVec.ofNat 64 j = plus v (i+j) := by
  simp only [plus,BitVec.ofNat_add,BitVec.add_assoc]

end Quic.ShellUDP.Send
