import Proofs.QuicDiscardSpaceWord
import Proofs.QuicDiscardSpaceARM64TimerChild
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 1900000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


variable {d : Children l} {u : TimerPlacement d}

open Quic.SetLossTimer (lossTimerOffset)

variable {h : TimerStart a s} {e : Loaded l a} {m : Bytes} {es : List TimerEvent}

theorem timer_stack_address (e : Loaded l a) {j : Nat} (hj : j < 80) :
    ((buffers a).stackWrite os.profile).Contains
      ((buffers a).childSP os.profile - 80 + BitVec.ofNat 64 j) ∧
      ((buffers a).childSP os.profile - 80 + BitVec.ofNat 64 j).toNat < ((buffers a).frameBase os.profile).toNat := by
  let st := timerStack os.profile (buffers a)
  have valid : st.Valid := Nat.le_trans (timer_stack e.geometry).2.1.2 e.geometry.write_valid
  have b : st.base = (buffers a).childSP os.profile - 80 := by cases os <;> rfl
  have size : st.size = 80 := by cases os <;> rfl
  rw [← b]
  exact timer_below e.geometry (offset_in valid (show inside st st.base st.size from
    ⟨Nat.le_refl _,Nat.le_refl _⟩) (by rw [size];omega))

theorem TimerResult.effect (r : TimerResult h e u m es t)
    (v : View (buffers a) (arena a s) m) :
    View (buffers a) (arena a t) (rearm m (connIndex (bytes a.initial.mem) (buffers a))) := by
  let value := (SetLossTimer.RFC9002.reference (timerInput m (connIndex (bytes a.initial.mem) (buffers a)))).2
  have f := a.input.connField 2304 (by decide) (by decide)
  rcases r.output with ⟨_,_,_,before,stored,outside,_⟩
  let q : State := {s with mem := before}
  have same : View (buffers a) (arena a q) m := by
    refine View.trans ?_ v
    intro i hi
    have nat := offset_nat e.geometry.stateValid (d := i) (w := 1) hi (by decide)
    change ((buffers a).state + BitVec.ofNat 64 i).toNat = (buffers a).state.toNat + i at nat
    unfold arena stateBytes
    rw [← nat,bytes_address,bytes_address]
    let addr := (buffers a).state + BitVec.ofNat 64 i
    have hit : (buffers a).ram.Contains addr := offset_in e.geometry.stateValid
      (show inside (buffers a).ram (buffers a).state (buffers a).extent from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi

    have eq : before.cells addr = s.mem.cells addr := by
      apply outside
      change ∀ j < 80, addr ≠ SetLossTimer.RFC9002.ARM64.frame s + BitVec.ofNat 64 j
      rw [h.frame_eq]
      intro j hj bad
      exact e.geometry.stateApart addr hit (bad.symm ▸ stack_in (timer_stack_address e hj).1)
    change UInt8.ofBitVec (before.read8 addr) = UInt8.ofBitVec (s.mem.read8 addr)
    unfold Memory.read8
    rw [eq]
  change t.mem = before.write64 (PTOPeriod.ARM64.ptr s 0 + lossTimerOffset) value at stored
  rw [h.args.1] at stored
  have result := word_effect (s:=q) (t:=t) same e f value stored
  rw [word_bytes] at result
  exact result

end Quic.DiscardSpace.Machine.ARM64
