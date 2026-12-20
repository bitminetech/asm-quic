import Proofs.QuicStreamOutDataKeep

namespace Quic.StreamOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.StreamRead (address)
open Quic.StreamFrame.Registered (address_add)

variable {p : Profile} {b : Buffers} {orig m : Bytes} {s : State} {prior : Word}

theorem rangeEnd (b : Buffers) (i : Nat) :
    rangeAt b i + 8 = address b.stream (136+16*i+8) :=
  address_add _ _ _

theorem Geometry.rangeStart (g : Geometry p b) {i : Nat} (lt : i < 4) :
    inside b.state (rangeAt b i) 8 := g.streamRead (i := 136+16*i) (by omega)

theorem Geometry.rangeStop (g : Geometry p b) {i : Nat} (lt : i < 4) :
    inside b.state (rangeAt b i + 8) 8 := by
  rw [rangeEnd]
  exact g.streamRead (i := 136+16*i+8) (by omega)

theorem ControlKeep.losses (h : ControlKeep b orig m) (g : Geometry p b)
    (old : Views prior orig) (data : LossImage b prior b.losses) :
    LossImage b (wordAt m) b.losses := by
  have eq (d : Nat) (fit : d+8 ≤ 352) (away : 56 ≤ d) :
      wordAt m (address b.stream d) = prior (address b.stream d) :=
    (h.stream g fit (.inr away)).trans (old _ (subvalid g.state (g.streamRead fit))).symm
  constructor
  · have count : wordAt m (b.stream+128) = prior (b.stream+128) := eq 128 (by decide) (by decide)
    rw [count]; exact data.count
  · intro i hi
    rw [rangeAt,eq _ (by omega) (by omega)]
    exact data.first i hi
  · intro i hi
    rw [rangeEnd,eq _ (by omega) (by omega),← rangeEnd]
    exact data.stop i hi

theorem controlsLosses (q : Source) (s : State) : (controls q s).losses = s.losses := by
  have fixed (v : State) (c : Control) : (control q v c).losses = v.losses := by
    rw [control_action]
    cases c.action v.flags (v.room q) v.gate <;> rfl
  rw [controls,fixed,fixed,fixed]

theorem priorControls (g : Geometry p b) (orig : Bytes) :
    Prior b.q (controls b.q (startState b orig)) :=
  Prior.controls (s := startState b orig) ⟨⟨Nat.zero_le _,g.slots⟩,rfl,rfl⟩

theorem ControlView.toData (g : Geometry p b) (old : Views prior orig)
    (fields : Inputs b prior) (h : ControlView b orig m (controls b.q (startState b orig))) :
    DataView p b orig m (controls b.q (startState b orig)) := by
  have before := priorControls g orig
  refine ⟨before.toWithin,h.keep.protected p,h.base,h.flags,?_,?_,?_,
    h.packetFlags,h.used,h.packet,h.wire,h.leading⟩
  · have sent : wordAt m (b.stream+104) = prior (b.stream+104) :=
      (h.keep.stream g (d := 104) (by decide) (by decide)).trans
        (old _ (subvalid g.state (g.streamRead (i := 104) (by decide)))).symm
    rw [sent,fields.sent,before.stream];rfl
  · have charged : wordAt m (b.connection+2120) = prior (b.connection+2120) :=
      (h.keep.conn g (d := 2120) (by decide)).trans
        (old _ (subvalid g.state (g.connectionRead (i := 2120) (by decide)))).symm
    rw [charged,before.connection];exact fields.charged
  · rw [controlsLosses]
    exact h.keep.losses g old fields.lost

end Quic.StreamOut.Registered
