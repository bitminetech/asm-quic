import Expected.QuicOnAckTimerStack
import Expected.QuicOnLossTimerTimerFields
import Expected.QuicOnLossTimerTimerImage

namespace Quic.OnAck.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.SetLossTimer.RFC9002 (inputsAt readSlots BufferLease)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt written subvalid)
open Quic.OnLossTimer.Registered (timer_slot)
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

def timerValue (p : Buffers) (m : Bytes) := (SetLossTimer.RFC9002.reference (timers p m)).2
def rearmed (p : Buffers) (m : Bytes) :=
  written m (p.connection + 2304) (timerValue p m)

variable {m : Bytes}

end Quic.OnAck.Registered
