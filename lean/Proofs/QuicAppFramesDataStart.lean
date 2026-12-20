import Proofs.QuicAppFramesDataView

namespace Quic.AppFrames.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt subvalid submem subinside)
open Quic.StreamRead (address)

set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {prior now : Word}
    {header payload : Nat → Prop} {job : Stream} {s : State} {calls : Calls p} {layout : WriterMap p}
    {x : Slot} {xs : List Slot} {slots : List (Nat × Address)}

theorem ControlKeep.state (h : ControlKeep b orig m) (g : Geometry p b)
    {v : Address} (hit : b.state.Contains v)
    (away : v.toNat < b.connection.toNat ∨ b.connection.toNat+2520 ≤ v.toNat) :
    m v.toNat = orig v.toNat := by
  have flag : (b.connection+72).toNat = b.connection.toNat+72 :=
    offset_nat (subvalid g.state g.connRange) (d := 72) (w := 8) (by change 72+8 ≤ 2520;decide) (by decide)
  have seq : (b.connection+224).toNat = b.connection.toNat+224 :=
    offset_nat (subvalid g.state g.connRange) (d := 224) (w := 8) (by change 224+8 ≤ 2520;decide) (by decide)
  refine h v ?_ ?_ (fun r => g.recordState v r hit) (g.stateWire v hit)
  all_goals simp only [Region.Contains,flag,seq];omega

theorem ControlKeep.prefix (h : ControlKeep b orig m) (g : Geometry p b)
    {d : Nat} (fit : d+8 ≤ 1480) :
    wordAt m (address b.arena d) = wordAt orig (address b.arena d) := by
  have := g.connStart
  have := g.conn
  have := g.tableEnd
  have span : inside b.state (address b.arena d) 8 :=
    inside_offset g.state (d := d) (by change d+8 ≤ b.q.arena;omega) (by decide)
  apply sameWord (subvalid g.state span) (includes (Nat.le_refl 8))
  intro v live
  refine h.state g (submem span live) (.inl ?_)
  have addr : (address b.arena d).toNat = b.arena.toNat+d :=
    offset_nat g.state (d := d) (w := 8) (by change d+8 ≤ b.q.arena;omega) (by decide)
  simp only [Region.Contains,addr] at live
  rw [g.connection_nat];omega

theorem ControlKeep.slot (h : ControlKeep b orig m) (g : Geometry p b)
    (hx : x ∈ b.slots) (old : Views prior orig) :
    SlotWords (b.stream x.index) prior (wordAt m) := by
  refine g.slotWords hx old (fun _ _ => rfl) ?_
  intro v hit
  refine h.state g (submem (g.streamRange hx) hit) (.inr ?_)
  simp only [Region.Contains,Buffers.slot,g.streamNat hx,Buffers.streamOffset] at hit
  rw [g.connection_nat]
  have := g.conn
  omega

def controlled (b : Buffers) (orig : Bytes) :=
  controls (readRequest b orig) (startState b orig)

theorem controlStatus (q : Request) (z : State) :
    (controls q z).connSent = z.connSent ∧ (controls q z).changed = z.changed := by
  have step (s : State) (c : Control) :
      (control q s c).connSent = s.connSent ∧ (control q s c).changed = s.changed := by
    unfold control;split <;> exact ⟨rfl,rfl⟩
  simp only [controls,List.foldl_cons,List.foldl_nil,(step _ _).1,(step _ _).2,and_self]

theorem ControlView.toData (g : Geometry p b) (old : Views prior orig) (input : Inputs b prior)
    (h : ControlView b orig m (controlled b orig)) :
    DataView p b orig m (controlled b orig) b.slots := by
  have init : Within (readRequest b orig) b.sent (startState b orig) :=
    ⟨Nat.zero_le _,g.slots,Nat.le_refl _,Nat.le_max_left _ _⟩
  have status := controlStatus (readRequest b orig) (startState b orig)
  refine ⟨init.controls,h.keep.protected p,h.gate g,?_,?_,h.flags,h.retirement,?_,?_,
    chainWords input.chain (fun _ hx => h.keep.slot g hx old),?_,h.packet,h.wire,h.leading⟩
  · have v : b.arena.toNat+8 ≤ 2^64 := subvalid g.state g.startWord
    have same : wordAt m b.arena = wordAt orig b.arena := by
      simpa [address] using h.keep.prefix g (d := 0) (by decide)
    rw [same,← old _ v];exact input.size
  · have v : (tablePtr b).toNat+8 ≤ 2^64 := subvalid g.state (indexTable g)
    have eq : wordAt m (tablePtr b) = wordAt orig (tablePtr b) := h.keep.prefix g (d := 928) (by decide)
    rw [eq,← old _ v];exact input.table
  · have v : (b.connection+2112).toNat+8 ≤ 2^64 := subvalid g.state (g.connectionRead (i := 2112) (by decide))
    have eq : wordAt m (b.connection+2112) = wordAt orig (b.connection+2112) :=
      h.keep.conn g (d := 2112) (by decide) (by decide)
    rw [eq,← old _ v];exact input.limit
  · have v : (b.connection+2120).toNat+8 ≤ 2^64 := subvalid g.state (g.connectionRead (i := 2120) (by decide))
    have eq : wordAt m (b.connection+2120) = wordAt orig (b.connection+2120) :=
      h.keep.conn g (d := 2120) (by decide) (by decide)
    rw [eq,← old _ v,controlled,status.1];exact input.charged
  · intro i delta eq
    rw [controlled,status.2] at eq
    contradiction

theorem DataView.unassigned (h : DataView p b orig m s (x::xs)) : DataView p b orig m s xs :=
  {h with chain := h.chain.2.2}

end Quic.AppFrames.Registered
