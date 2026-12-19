import Proofs.QuicOnLossTimerTimerStack
import Proofs.QuicOnLossTimerTimerLink


namespace Quic.OnLossTimer.Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.SetLossTimer.RFC9002 (readSlots BufferLease)
open Quic.PTOPeriod (apart connectionSize)
open Quic.HeapAlloc.Registered (offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

variable {pr : Profile} {p : Buffers} {mem : Bytes} {v : Address}

def publicSlots : List Nat :=
  [400,832,408,896,1328,904,1392,1824,1400,8,16,72,2272,2280,2096,2296,2352,2360,856]

theorem public_slot_bounds {i : Nat} (h : i ∈ publicSlots) : i+8 ≤ 2520 ∧ i%8=0 :=
  (show ∀ j ∈ publicSlots, j+8 ≤ 2520 ∧ j%8=0 by decide +kernel) i h

theorem timer_slots (conn : Address) :
    readSlots conn = publicSlots.map (fun i => conn + BitVec.ofNat 64 i) := by
  simp only [readSlots,SetLossTimer.connectionReadSlots,SetLossTimer.spaceBase,
    List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,BitVec.add_assoc]
  rfl

theorem timer_slot {conn : Address} (h : v ∈ readSlots conn) :
    ∃ i, i + 8 ≤ 2520 ∧ i % 8 = 0 ∧ v = conn + BitVec.ofNat 64 i := by
  rw [timer_slots] at h
  obtain ⟨i,mem,rfl⟩ := List.mem_map.mp h
  exact ⟨i,(public_slot_bounds mem).1,(public_slot_bounds mem).2,rfl⟩


open Quic.StreamFree.Registered (subvalid submem)
open Quic.HeapAlloc.Registered (inside_offset)

theorem Geometry.clock (g : Geometry pr p) : inside p.arena p.clock 8 := by
  have := g.slot
  exact inside_offset g.state (d := 208) (by change 216 ≤ p.extent;omega) (by decide)

theorem Geometry.now (g : Geometry pr p) : p.clock.toNat = p.state.toNat + 208 := by
  have := g.slot
  exact offset_nat g.state (d := 208) (w := 8) (by change 216 ≤ p.extent;omega) (by decide)

theorem Geometry.clockAlign (g : Geometry pr p) : p.clock.toNat % 8 = 0 := by
  rw [g.now,Nat.add_mod,g.stateAlign]

theorem Geometry.timer_read (g : Geometry pr p) (h : v ∈ readSlots p.connection) :
    inside p.arena v 8 ∧ v.toNat % 8 = 0 := by
  obtain ⟨i,bound,align,rfl⟩ := timer_slot h
  refine ⟨g.connWord bound,?_⟩
  have pos := g.at_conn bound
  change (p.connection+BitVec.ofNat 64 i).toNat = _ at pos
  rw [pos,Nat.add_mod,g.connExtent.1,align]

theorem Geometry.timer_apart (g : Geometry pr p) :
    Quic.PTOPeriod.apart p.connection connectionSize p.clock 8 := by
  apply apart_regions (subvalid g.state g.connection) (subvalid g.state g.clock)
  intro x h t
  have l : p.connection.toNat ≤ x.toNat := h.1
  have u : x.toNat < p.clock.toNat + 8 := t.2
  rw [g.conn_nat] at l
  rw [g.now] at u
  have := g.afterHeader
  omega

def timerLease (g : Geometry pr p) : BufferLease p.connection p.clock where
  readable := p.arena.Contains
  exclusivelyWritable := p.arena.Contains
  connExtent := g.connExtent
  clockExtent := ⟨g.clockAlign,subvalid g.state g.clock⟩
  separate := g.timer_apart
  reads := by
    intro v hv j hj
    rcases List.mem_cons.mp hv with rfl|h
    · exact offset_in g.state g.clock hj
    · exact offset_in g.state (g.timer_read (List.mem_append_left _ h)).1 hj
  readsRFC := fun _ hv _ hj => offset_in g.state (g.timer_read hv).1 hj
  writeTimer := fun _ hj =>
    offset_in g.state (g.connWord (off := 2304) (by decide)) hj

end Quic.OnLossTimer.Registered
