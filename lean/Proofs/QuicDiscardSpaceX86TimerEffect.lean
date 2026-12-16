import Proofs.QuicDiscardSpaceWord
import Proofs.QuicDiscardSpaceX86TimerChild
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {u : TimerPlacement d}

open Quic.SetLossTimer (lossTimerOffset)

variable {h : TimerStart a s} {e : Loaded l a} {m : Bytes} {es : List TimerEvent}

theorem timer_stack_address (e : Loaded l a) {j : Nat} (hj : j < 64) :
    ((buffers a).stackWrite os.profile).Contains
      ((buffers a).childSP os.profile - 64 + BitVec.ofNat 64 j) ∧
      ((buffers a).childSP os.profile - 64 + BitVec.ofNat 64 j).toNat < ((buffers a).frameBase os.profile).toNat := by
  let st := timerStack os.profile (buffers a)
  have valid : st.Valid := Nat.le_trans (timer_stack e.geometry).2.1.2 e.geometry.write_valid
  have b : st.base = (buffers a).childSP os.profile - 64 := by cases os <;> rfl
  have size : st.size = 72 := by cases os <;> rfl
  rw [← b]
  exact timer_below e.geometry (offset_in valid (show inside st st.base st.size from
    ⟨Nat.le_refl _,Nat.le_refl _⟩) (by rw [size];omega))

theorem TimerResult.effect (r : TimerResult h e u m es t)
    (v : View (buffers a) (arena a s) m) :
    View (buffers a) (arena a t) (rearm m (connIndex (bytes a.initial.mem) (buffers a))) := by
  let value := (SetLossTimer.RFC9002.reference (timerInput m (connIndex (bytes a.initial.mem) (buffers a)))).2
  have f := a.input.connField 2304 (by decide) (by decide)
  rcases r.output with ⟨_,_,before,stored,outside⟩
  let q : Cpu := {s with mem := before}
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

    apply congrArg UInt8.ofBitVec
    apply outside
    change PTOPeriod.apart addr 1 (s.regs.rsp - 64) 64
    rw [h.sp_eq]
    intro k hk j hj bad
    have zero : k = 0 := by omega
    rw [zero,show addr + BitVec.ofNat 64 0 = addr from BitVec.add_zero addr] at bad
    exact e.geometry.stateApart addr hit (bad.symm ▸ stack_in (timer_stack_address e hj).1)
  change t.mem = before.writeSize .q (s.regs.rdi + lossTimerOffset) value at stored
  rw [h.conn] at stored
  have result := word_effect (s:=q) (t:=t) same e f value stored
  rw [word_bytes] at result
  exact result

end Quic.DiscardSpace.Machine.X86_64
