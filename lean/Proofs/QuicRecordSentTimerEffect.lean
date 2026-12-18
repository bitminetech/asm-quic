import Proofs.QuicRecordSentTimerFields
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




open Quic.StreamFree.Registered (Spill written)

def privateStack (p : Profile) (b : Buffers) (v : Address) :=
  (b.scratch p).Contains v ∧ v.toNat < (b.fp p).toNat

def timerWrite (p : Profile) (b : Buffers) (v : Address) :=
  b.arena.Contains v ∨ privateStack p b v

theorem timer_allowed {v} (h : timerWrite p b v) : Writable p b v :=
  h.elim Or.inl (fun st => .inr st.1)

theorem timer_view {before n : Bytes} (g : Geometry p b) (a : Agrees b orig x)
    (yes : x.eliciting) (h : View b m (placed b orig x.sent))
    (kept : ∀ v : Address, ¬ privateStack p b v → before v.toNat = m v.toNat)
    (store : n = written before (b.conn x + 2304) (choose x.timer)) :
    View b n (placed b orig x.after) := by
  have prior : View b before (placed b orig x.sent) := by
    intro v hit
    refine (kept v ?_).trans (h v hit)
    intro st
    have cell := submem (Geometry.scratchStack p b) st.1
    exact hit.elim (fun i => g.eventApart (by simp) v i cell)
      (fun i => g.stateApart (by simp) v i cell)
  have eq : n = written before (b.conn x + 2304) (BitVec.ofNat 64 (choose x.timer).toNat) := by
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]; exact store
  rw [Input.after,if_pos yes]
  exact ((a.connField g (d := 2304) (by decide) (by decide)).store g prior
    (choose x.timer).isLt eq).1

theorem timer_spill {n : Bytes} {base : Address} {values : List Address} (g : Geometry p b)
    (slots : ∀ i < values.length, Cell p b (base + BitVec.ofNat 64 (8*i)))
    (pos : ∀ i < values.length, (b.fp p).toNat ≤ (base + BitVec.ofNat 64 (8*i)).toNat)
    (saved : Spill base values m)
    (frame : ∀ v : Address, ¬ timerWrite p b v → n v.toNat = m v.toNat) :
    Spill base values n := by
  intro i hi
  refine Eq.trans ?_ (saved i hi)
  apply congrArg (BitVec.ofNat 64)
  apply StreamDropRx.readLE_agree
  intro j hj
  have slot := slots i hi
  let u := base + BitVec.ofNat 64 (8*i)
  have eq : (u + BitVec.ofNat 64 j).toNat = u.toNat + j :=
    offset_nat (subvalid g.stack slot.read) (w := 1) hj (by decide)
  rw [← eq]
  apply frame
  rintro (state|st)
  · exact g.stateApart (by simp) _ state (offset_in g.stack slot.read hj)
  · have lo : (b.fp p).toNat ≤ u.toNat := pos i hi
    exact Nat.not_lt_of_le (eq.symm ▸ Nat.le_trans lo (Nat.le_add_right _ _)) st.2

end Quic.RecordSent.Registered
