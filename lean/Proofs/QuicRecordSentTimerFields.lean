import Proofs.QuicRecordSentTimerGeometry
import Proofs.QuicDiscardSpaceTimerInputs
import Proofs.QuicRecordSentArithmetic

namespace Quic.RecordSent.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)

variable {p : Profile} {b : Buffers} {m orig : Bytes} {x : Input} {d : Nat}


open Quic.StreamFree.Registered (submem)


open Quic.Put24.Contract (Load)
open Quic.SetLossTimer.RFC9002
open Quic.SetLossTimer.RFC9002.Registered (setup stackRegion stackDepth returnSlot codeRegions)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {l : Load p} {c : Calls p}



open Quic.DiscardSpace.Registered (timer_slot match_public public_slot_bounds)
open Quic.PTOPeriod (apart connectionSize)
variable {v : Address}

theorem Agrees.timer_read (a : Agrees b orig x) (g : Geometry p b)
    (h : v ∈ readSlots (b.conn x)) : ∃ i, Field b v i := by
  obtain ⟨i,bound,align,rfl⟩ := timer_slot h
  exact ⟨_,a.connField g bound align⟩

theorem Agrees.timer_apart (a : Agrees b orig x) (g : Geometry p b) :
    apart (b.conn x) connectionSize (b.state + 208) 8 := by
  have low := a.valid.header
  have area := a.connArea g
  have pos : (b.conn x).toNat = b.state.toNat + x.conn := by
    simpa using (a.connField g (d := 0) (by decide) (by decide)).pos
  have now := (a.clockField g).pos
  intro i hi j hj eq
  change i < 2520 at hi
  have lhs := offset_nat (show (Region.mk (b.conn x) 2520).Valid from subvalid g.state area)
    (show i+1 ≤ 2520 by omega) (by decide : 0 < 1)
  have rhs := offset_nat (show (Region.mk (b.state + 208) 8).Valid from (a.clockField g).fit g)
    (show j+1 ≤ 8 by omega) (by decide : 0 < 1)
  dsimp only at lhs rhs
  rw [eq] at lhs
  omega

def timerLease (a : Agrees b orig x) (g : Geometry p b) :
    BufferLease (b.conn x) (b.state + 208) where
  readable := b.arena.Contains
  exclusivelyWritable := b.arena.Contains
  connExtent := ⟨a.connAligned g,Nat.le_trans (a.connArea g).2 g.state⟩
  clockExtent := ⟨(a.clockField g).aligned,(a.clockField g).fit g⟩
  separate := a.timer_apart g
  reads := by
    intro v hv j hj
    rcases List.mem_cons.mp hv with rfl|h
    · exact offset_in g.state ((a.clockField g).hit) hj
    · obtain ⟨i,f⟩ := a.timer_read g (List.mem_append_left _ h)
      exact offset_in g.state (f.hit) hj
  readsRFC := by
    intro v hv j hj
    obtain ⟨i,f⟩ := a.timer_read g hv
    exact offset_in g.state (f.hit) hj
  writeTimer := fun _ hj =>
    offset_in g.state ((a.connField g (d := 2304) (by decide) (by decide)).hit) hj


theorem timer_values (a : Agrees b orig x) (g : Geometry p b)
    (h : View b m (placed b orig x.sent)) (read : Address → Address)
    (same : ∀ v i, Field b v i → read v = wordAt m v) :
    inputsAt read (b.conn x) (b.state + 208) = x.timer := by
  apply match_public
  · have f := a.clockField g
    exact (same _ _ f).trans (f.read g h)
  · intro i hi
    obtain ⟨fit,al⟩ := public_slot_bounds hi
    have f := a.connField g fit al
    have bound : x.conn + i < 2^64 := by
      have := a.valid.separate
      have := a.valid.fits
      have := a.valid.extent
      omega
    simp only [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
    exact (same _ _ f).trans (f.read g h)

end Quic.RecordSent.Registered
