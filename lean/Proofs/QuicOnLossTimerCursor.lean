import Proofs.QuicOnLossTimerWords
import Proofs.QuicOnLossTimerSelection
import Requirements.QuicSetLossTimerRFC9002
import Expected.QuicSpaceContract

namespace Quic.OnLossTimer.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.SetLossTimer (Space spaceBase unset)

variable {p : Profile} {b : Buffers} {s : Space} {mem m : Bytes}

def timers (b : Buffers) (m : Bytes) :=
  SetLossTimer.RFC9002.inputsAt (wordAt m) b.connection b.clock

def lossTime (b : Buffers) (m : Bytes) (s : Space) : Address :=
  ((timers b m).recovery.space s).lossTime

def low (t : Space → Address) (best : Option Space) := (best.map t).getD unset

theorem valid_id (s : Space) : Quic.Space.Registered.validIndex s.id := by
  unfold Quic.Space.Registered.validIndex;cases s <;> decide

theorem decoder (s : Space) :
    Quic.Space.Registered.result s.id = BitVec.ofNat 64 (Quic.Space.offset s.layout) := by
  cases s <;> rfl

theorem View.arena (h : View b mem m) (g : Geometry p b) {v : Address} {i : Nat}
    (addr : v = b.state + BitVec.ofNat 64 i) (fit : i+8 ≤ b.extent)
    (align : i % 8 = 0) : Word p b mem v (wordAt m v) := by
  subst v
  have same := h.region g.state (.inr rfl)
  have grant := arenaWord g same fit align
  have pos : (b.state + BitVec.ofNat 64 i).toNat = b.state.toNat + i :=
    offset_nat g.state fit (by decide)
  rw [read_view] at grant
  unfold wordAt
  rw [pos]
  exact grant

theorem View.field (h : View b mem m) (g : Geometry p b) (s : Space)
    {off : Nat} (fit : off+8 ≤ 496) (al : off % 8 = 0) :
    let v := spaceBase b.connection s + BitVec.ofNat 64 off
    Word p b mem v (wordAt m v) := by
  have lim : Quic.Space.offset s.layout ≤ 1336 := by cases s <;> decide
  have div : Quic.Space.offset s.layout % 8 = 0 := by cases s <;> decide
  have bound := g.slot
  have aligned := g.connAlign
  apply h.arena g (i := b.conn + Quic.Space.offset s.layout + off)
  · simp only [spaceBase,Buffers.connection,BitVec.ofNat_add,BitVec.add_assoc]
  · omega
  · omega

theorem View.loss (h : View b mem m) (g : Geometry p b) (s : Space) :
    Word p b mem (spaceBase b.connection s + 56) (lossTime b m s) :=
  h.field g s (off := 56) (by decide) (by decide)

end Quic.OnLossTimer.Registered
