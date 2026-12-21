import Proofs.QuicOnAckTimerLayout
import Proofs.QuicOnAckMaximum
import Proofs.QuicOnLossTimerTimerInputs

namespace Quic.OnAck.Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.SetLossTimer.RFC9002 (inputsAt readSlots BufferLease)
open Quic.HeapAlloc.Registered (offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt written subvalid submem)
open Quic.OnLossTimer.Registered (publicSlots public_slot_bounds timer_slots timer_slot match_public)

variable {pr : Profile} {p : Buffers} {mem : Bytes} {v : Address}

theorem Geometry.timer_read (g : Geometry pr p) (h : v ∈ readSlots p.connection) :
    inside p.state v 8 ∧ v.toNat % 8 = 0 := by
  obtain ⟨i,bound,align,rfl⟩ := timer_slot h
  exact ⟨g.connHit bound (by decide),g.connAligned bound align⟩

def timerLease (g : Geometry pr p) : BufferLease p.connection p.clock where
  readable := p.state.Contains
  exclusivelyWritable := p.state.Contains
  connExtent := g.sampleState
  clockExtent := ⟨g.clockAligned,subvalid g.state g.clockAccess⟩
  separate := g.clockApart
  reads := by
    intro v hv j hj
    rcases List.mem_cons.mp hv with rfl|h
    · exact offset_in g.state g.clockAccess hj
    · exact offset_in g.state (g.timer_read (List.mem_append_left _ h)).1 hj
  readsRFC := fun _ hv _ hj => offset_in g.state (g.timer_read hv).1 hj
  writeTimer := fun _ hj =>
    offset_in g.state (g.connHit (d := 2304) (n := 8) (by decide) (by decide)) hj

def timers (p : Buffers) (m : Bytes) := inputsAt (wordAt m) p.connection p.clock

def View (p : Buffers) (mem m : Bytes) := ∀ v : Address, p.state.Contains v → mem v.toNat = m v.toNat

theorem Installed.view {m : Bytes} {slots} (bank : Installed pr p m mem slots) (g : Geometry pr p) :
    View p mem m := fun _ hit => bank.arena g hit

theorem timer_inputs (g : Geometry pr p) {m : Bytes} (v : View p mem m)
    (read : Address → Address) (agreement : ∀ x, inside p.state x 8 → read x = wordAt mem x) :
    inputsAt read p.connection p.clock = timers p m := by
  apply match_public
  · exact (agreement _ g.clockAccess).trans (sameWord g.state g.clockAccess v)
  · intro i h
    have hit := g.connHit (d := i) (n := 8) (public_slot_bounds h).1 (by decide)
    exact (agreement _ hit).trans (sameWord g.state hit v)

def timerValue (p : Buffers) (m : Bytes) := (SetLossTimer.RFC9002.reference (timers p m)).2
def rearmed (p : Buffers) (m : Bytes) :=
  written m (p.connection + 2304) (timerValue p m)

theorem Geometry.timerWord (g : Geometry pr p) : inside p.state (p.connection + 2304) 8 :=
  g.connHit (d := 2304) (n := 8) (by decide) (by decide)

variable {b : Buffers} {m : Bytes}
def privateStack (p : Profile) (b : Buffers) (v : Address) :=
  (b.scratch p).Contains v ∧ v.toNat < (b.fp p).toNat

def timerWrite (p : Profile) (b : Buffers) (v : Address) :=
  b.state.Contains v ∨ privateStack p b v

theorem timer_allowed {v} (h : timerWrite pr b v) : Writable pr b v :=
  h.elim Or.inl (fun st => .inr st.1)



theorem Installed.timer {before after : Bytes} {slots} (bank : Installed pr b m mem slots)
    (g : Geometry pr b)
    (kept : ∀ v : Address, ¬ privateStack pr b v → before v.toNat = mem v.toNat)
    (store : after = written before (b.connection + 2304) (timerValue b m)) :
    Installed pr b (rearmed b m) after slots := by
  have earlier : Installed pr b m before slots := by
    refine ⟨fun v outside => (kept v (fun bits => outside bits.1)).trans (bank.outside v outside),?_,bank.aligned⟩
    intro d w member
    have span := (bank.aligned _ _ member).1
    have low := (bank.aligned _ _ member).2.1
    refine (sameWord (subvalid g.scratch span)
      (show inside (Region.mk (cell pr b d) 8) (cell pr b d) 8 from ⟨Nat.le_refl _,Nat.le_refl _⟩)
      ?_).trans (bank.value _ _ member)
    intro j area
    apply kept
    intro bad
    have start : (cell pr b d).toNat ≤ j.toNat := area.1
    exact Nat.not_lt_of_le (Nat.le_trans (by rw [low];omega) start) bad.2
  exact earlier.update g g.timerWord store

end Quic.OnAck.Registered
