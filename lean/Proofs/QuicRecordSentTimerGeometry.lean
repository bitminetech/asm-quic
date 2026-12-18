import Proofs.QuicRecordSentTimerLink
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



def timerStack (p : Profile) (b : Buffers) := stackRegion (timerProfile p) (b.childSP p)

theorem timer_slot_size (p : Profile) : returnSlot (timerProfile p) = p.stack := by cases p <;> rfl

theorem timer_stack (g : Geometry p b) :
    stackDepth (timerProfile p) ≤ (b.childSP p).toNat ∧
    inside (b.scratch p) (timerStack p b).base (timerStack p b).size ∧
    (timerStack p b).base.toNat + (timerStack p b).size = (b.fp p).toNat := by
  have := g.child_nat
  have := g.fp_nat
  have := g.below
  have := g.stack_nat
  have base : (timerStack p b).base = b.stackBase p := by
    simp only [timerStack,stackRegion,Buffers.childSP,Buffers.fp,Buffers.stackBase,writable,BitVec.ofNat_add]
    bv_omega
  have size : (timerStack p b).size = stackDepth (timerProfile p) + p.stack := by
    simp only [timerStack,stackRegion,timer_slot_size]
  simp only [inside,Buffers.scratch,base,size,writable] at *
  omega

theorem timer_below (g : Geometry p b) {v} (h : (timerStack p b).Contains v) :
    (b.scratch p).Contains v ∧ v.toNat < (b.fp p).toNat := by
  obtain ⟨_,fit,hi⟩ := timer_stack g
  exact ⟨⟨Nat.le_trans fit.1 h.1,Nat.lt_of_lt_of_le h.2 fit.2⟩,Nat.lt_of_lt_of_eq h.2 hi⟩

theorem Agrees.connArea (a : Agrees b orig x) (g : Geometry p b) :
    inside b.arena (b.conn x) PTOPeriod.connectionSize := by
  have := a.valid.separate
  have := a.valid.fits
  exact inside_offset g.state (d := x.conn)
    (by change x.conn + 2520 ≤ b.extent; rw [a.extent]; omega) (by decide)

theorem timer_geometry (e : Located l c b) (r : Resolved l c) (link : l.linkedEntry = (linkMap p).entry)
    (g : Geometry p b) (a : Agrees b orig x) :
    SetLossTimer.RFC9002.Registered.Geometry c.timer (b.childSP p) (b.conn x) (b.state + 208) := by
  have st := timer_stack g
  have window := timerInside e r link g
  have conn := a.connArea g
  have clock := a.clockField g
  have stack {v} (hit : (timerStack p b).Contains v) :=
    submem (Geometry.scratchStack p b) (timer_below g hit).1
  have data {v} (h : (Region.mk (b.conn x) PTOPeriod.connectionSize).Contains v) :
      b.arena.Contains v := submem conn h
  refine ⟨⟨g.child_aligned.trans (timer_slot_size p).symm,a.connAligned g,clock.aligned⟩,
    st.1,subvalid g.scratch st.2.1,?_,?_,timer_outside r⟩
  · intro z mem v hv hz
    apply g.stateApart (r := b.stack p) (by simp) v _ (stack hv)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact data hz
    · exact submem clock.hit hz
  · have safe {z : Region} (h : z ∈ b.images p) :
        z.Valid ∧ (timerStack p b).Disjoint z ∧
          (Region.mk (b.conn x) PTOPeriod.connectionSize).Disjoint z :=
      ⟨g.executable h,fun v hv => g.stackApart h v (stack hv),
       fun v hv => g.stateApart (List.mem_cons_of_mem _ h) v (data hv)⟩
    intro z mem
    simp only [codeRegions,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · rw [← e.timer]; exact safe (by simp [Buffers.images,Buffers.timerCode])
    · rw [← r.nested,← e.space]; exact safe (by simp [Buffers.images,Buffers.spaceCode])
    · rw [← e.period]; exact safe (by simp [Buffers.images,Buffers.periodCode])
    · have code := safe (z := b.code p) (by simp [Buffers.images])
      exact ⟨subvalid g.code window,fun v hv hz => code.2.1 v hv (submem window hz),
        fun v hv hz => code.2.2 v hv (submem window hz)⟩

end Quic.RecordSent.Registered
