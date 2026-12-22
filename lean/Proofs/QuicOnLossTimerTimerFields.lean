import Expected.QuicOnLossTimerTimerFields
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
