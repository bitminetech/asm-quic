import Proofs.QuicFramesOutGate
import Proofs.QuicFramesOutReadWord
import Proofs.QuicFramesOutInitial

namespace Quic.FramesOut.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (inside_offset)
open Quic.StreamFree.Registered (wordAt written subvalid subinside wordPreserved)

variable {p : Profile} {b : Buffers} {m t u : Bytes} {slots : List (Nat × Address)}
    {v w : Address}

/-- Live congestion and packet data are read immediately before admission. -/
structure GateValues (b : Buffers) (m : Bytes) (v : MayElicit.Input) : Prop where
  flags : wordAt m (b.packet + 40) = v.packetFlags.toBitVec
  used : wordAt m (b.packet + 48) = v.referenceCount.toBitVec
  count : wordAt m (b.connection + 2216) = v.sentCount.toBitVec
  capacity : wordAt m (b.connection + 2200) = v.sentCapacity.toBitVec
  flight : wordAt m (b.connection + 2224) = v.inFlight.toBitVec
  window : wordAt m (b.connection + 2232) = v.congestionWindow.toBitVec
  space : wordAt m b.sprec = v.spaceFlags.toBitVec

def gateInput (p : Profile) (b : Buffers) (word : Word) : MayElicit.Input :=
  ⟨.ofBitVec (word (b.connection + 2216)), .ofBitVec (word (b.connection + 2200)),
   .ofBitVec (word (b.connection + 2224)), .ofBitVec (word (b.connection + 2232)),
   .ofBitVec (word (b.packet + 40)), .ofBitVec (word (b.packet + 40 + 8)),
   .ofBitVec (word (gateSpace p b)), .ofBitVec (word (localPtr p b 48))⟩

theorem Installed.gateInput_eq (bank : Installed p b m t slots) (g : Geometry p b)
    {current : Word} {gate : MayElicit.Input} (fields : GateValues b m gate)
    (now : Views current t) {need : UInt64} (needs : (bodyStart p + 48,need.toBitVec) ∈ slots) :
    gateInput p b current = {gate with needsReference := need} := by
  have conn (d : Nat) (fit : d + 8 ≤ 2240) :
      current (b.connection + BitVec.ofNat 64 d) = wordAt m (b.connection + BitVec.ofNat 64 d) := by
    have insideConn := subinside g.gateConnection
      (inside_offset (subvalid g.state g.gateConnection) fit (by decide))
    have valid := subvalid g.state insideConn
    rw [now _ valid]
    exact sameWord g.state insideConn (fun _ => bank.state g)
  have packet (d : Nat) (fit : d + 8 ≤ 160) :
      current (b.packet + BitVec.ofNat 64 d) = wordAt m (b.packet + BitVec.ofNat 64 d) := by
    have hit := inside_offset g.record fit (by decide)
    have valid : (b.packet + BitVec.ofNat 64 d).toNat + 8 ≤ 2^64 := subvalid g.record hit
    rw [now _ valid]
    exact sameWord g.record hit (fun _ => bank.record g)
  have space : current (gateSpace p b) = gate.spaceFlags.toBitVec := by
    rw [now _ (subvalid g.state g.gateSpaceHit),bank.arenaWord g g.gateSpaceHit]
    exact fields.space
  have yes : current (localPtr p b 48) = need.toBitVec := by
    rw [now (localPtr p b 48) (subvalid g.scratch (bank.aligned _ _ needs).1)]
    exact bank.value _ _ needs
  have flags : current (b.packet+40) = gate.packetFlags.toBitVec :=
    (packet 40 (by decide)).trans fields.flags
  have used : current (b.packet+40+8) = gate.referenceCount.toBitVec := by
    rw [BitVec.add_assoc]
    exact (packet 48 (by decide)).trans fields.used
  have sent : current (b.connection+2216) = gate.sentCount.toBitVec :=
    (conn 2216 (by decide)).trans fields.count
  have cap : current (b.connection+2200) = gate.sentCapacity.toBitVec :=
    (conn 2200 (by decide)).trans fields.capacity
  have flight : current (b.connection+2224) = gate.inFlight.toBitVec :=
    (conn 2224 (by decide)).trans fields.flight
  have window : current (b.connection+2232) = gate.congestionWindow.toBitVec :=
    (conn 2232 (by decide)).trans fields.window
  unfold gateInput
  rw [space,yes,used,flags,sent,cap,flight,window]

theorem sameKey {u v : MayElicit.Resources.Key}
    (areas : ∀ i, u.base i = v.base i) (ret : u.continuation = v.continuation) : u = v := by
  rcases u with ⟨a,x⟩
  rcases v with ⟨b,y⟩
  have h : a = b := funext areas
  have k : x = y := ret
  rw [h,k]

end Quic.FramesOut.Registered
