import Expected.QuicDiscardSpacePublic
import Proofs.QuicDiscardSpaceTimerLink
import Proofs.QuicDiscardSpaceFields

namespace Quic.DiscardSpace.Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.SetLossTimer.RFC9002 (readSlots BufferLease)
open Quic.PTOPeriod (apart connectionSize)
open Quic.HeapAlloc.Registered (offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

variable {pr : Profile} {p : Buffers} {mem : Bytes} {v : Address}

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

theorem Input.lower_bound (a : Input mem p) : 1480 ≤ connIndex mem p := by
  have low := a.toNode.range.1
  simp only [DropSpaceRecords.decode,HeapAlloc.fixedBytes] at low
  unfold connIndex
  exact low

theorem Input.clock (a : Input mem p) : Field p (p.state + 208) 208 := by
  have hi := (full a).2
  exact ⟨rfl,by omega,by decide⟩

theorem Input.connection (a : Input mem p) : Field p (ptrConn mem p) (connIndex mem p) := by
  obtain ⟨al,hi⟩ := full a
  refine ⟨?_,by omega,al⟩
  rw [ptrConn,← conn_nat mem p,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem Input.timer_read (a : Input mem p) (h : v ∈ readSlots (ptrConn mem p)) :
    ∃ i, Field p v i := by
  obtain ⟨i,bound,align,rfl⟩ := timer_slot h
  exact ⟨_,a.connField i bound align⟩

theorem Input.timer_apart (a : Input mem p) (g : Geometry pr p) :
    apart (ptrConn mem p) connectionSize (p.state + 208) 8 := by
  have low := a.lower_bound
  have area := a.connArea g
  have clock := a.clock.area g
  have pos : (ptrConn mem p).toNat = p.state.toNat + connIndex mem p := by
    rw [a.connection.pos]
    exact offset_nat g.stateValid a.connection.fit (by decide : 0 < 8)
  have now : (p.state + 208).toNat = p.state.toNat + 208 :=
    offset_nat g.stateValid a.clock.fit (by decide : 0 < 8)
  intro i hi j hj eq
  change i < 2520 at hi
  have lhs := offset_nat (show (Region.mk (ptrConn mem p) 2520).Valid from
    Nat.le_trans area.2 g.stateValid) (show i+1 ≤ 2520 by omega) (by decide : 0 < 1)
  have rhs := offset_nat (show (Region.mk (p.state + 208) 8).Valid from a.clock.valid g)
    (show j+1 ≤ 8 by omega) (by decide : 0 < 1)
  dsimp only at lhs rhs
  rw [eq] at lhs
  omega

def timerLease (a : Input mem p) (g : Geometry pr p) :
    BufferLease (ptrConn mem p) (p.state + 208) where
  readable := p.ram.Contains
  exclusivelyWritable := p.ram.Contains
  connExtent := ⟨a.connection.aligned g,Nat.le_trans (a.connArea g).2 g.stateValid⟩
  clockExtent := ⟨a.clock.aligned g,a.clock.valid g⟩
  separate := a.timer_apart g
  reads := by
    intro v hv j hj
    rcases List.mem_cons.mp hv with rfl|h
    · exact offset_in g.stateValid (a.clock.area g) hj
    · obtain ⟨i,f⟩ := a.timer_read (List.mem_append_left _ h)
      exact offset_in g.stateValid (f.area g) hj
  readsRFC := by
    intro v hv j hj
    obtain ⟨i,f⟩ := a.timer_read hv
    exact offset_in g.stateValid (f.area g) hj
  writeTimer := fun _ hj =>
    offset_in g.stateValid ((a.connField 2304 (by decide) (by decide)).area g) hj

end Quic.DiscardSpace.Registered
