import Proofs.QuicFramesOutDataView

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.StreamOut.Registered (regionByte)
open Quic.StreamRead (snapshot address)
open Quic.AppFrames.Registered (Slot SlotWords Updated)

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {q : State}
    {slots : List (Nat × Address)} {n : Nat}

theorem Geometry.packetRead (g : Geometry p b) {d : Nat} (fit : d+8 ≤ 160) :
    inside b.record (b.packet + BitVec.ofNat 64 d) 8 :=
  inside_offset g.record fit (by decide)

theorem DataView.initialState (g : Geometry p b) {word : Word} (fields : Inputs b word)
    (original : Views word m) :
    DataView p b m m (initial b (byteView m)) := by
  have pkt (d : Nat) (fit : d + 8 ≤ 160) :=
    original _ (subvalid g.record (g.packetRead fit))
  have conn (d : Nat) (fit : d + 8 ≤ 2520) :=
    original _ (subvalid g.state (g.connectionRead fit))
  have sp (d : Nat) (fit : d + 8 ≤ 496) :=
    original _ (subvalid g.state (g.spaceRead fit))
  have base : word b.sprec = wordAt m b.sprec := by simpa using sp 0 (by decide)
  refine ⟨(g.validInput (wordAt m) (byteView m)).initial,fun _ _ => rfl,
    base.symm.trans fields.keys,(sp 40 (by decide)).symm.trans fields.ackCount,
    (sp 48 (by decide)).symm.trans fields.ackAt,(sp 384 (by decide)).symm.trans fields.cryptoSent,
    (conn 72 (by decide)).symm.trans fields.controls,?_,?_,?_,fun _ _ => rfl,
    (pkt 40 (by decide)).symm.trans fields.flags,(pkt 48 (by decide)).symm.trans fields.used,
    ?_,fun _ _ => rfl,fun _ _ _ _ _ => rfl⟩
  · refine (conn 224 (by decide)).symm.trans (fields.retire.trans ?_)
    simp only [initial,AppFrames.initial,AppFrames.State.retirement]
    split <;> rfl
  · exact (congrArg BitVec.toNat (conn 2120 (by decide)).symm).trans fields.charged
  · intro i delta eq
    cases eq
  · intro i hi
    simp [initial,AppFrames.initial] at hi

theorem Installed.arenaWord (bank : Installed p b m t slots) (g : Geometry p b)
    {v : Address} (hit : inside b.state v 8) :
    wordAt t v = wordAt m v :=
  sameWord g.state hit (fun _ => bank.state g)

theorem Installed.recordWord (bank : Installed p b m t slots) (g : Geometry p b)
    {v : Address} (hit : inside b.record v 8) :
    wordAt t v = wordAt m v :=
  sameWord g.record hit (fun _ => bank.record g)

theorem Installed.withCurrent (bank : Installed p b m t slots) : Installed p b t t slots :=
  ⟨fun _ _ => rfl,bank.value,bank.aligned⟩

end Quic.FramesOut.Registered
