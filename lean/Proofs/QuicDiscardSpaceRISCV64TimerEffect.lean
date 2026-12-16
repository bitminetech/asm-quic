import Proofs.QuicDiscardSpaceWord
import Proofs.QuicDiscardSpaceRISCV64TimerChild
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {d : Children l} {u : TimerPlacement d}

open Quic.SetLossTimer (lossTimerOffset)

variable {h : TimerStart a s} {e : Loaded l a} {m : Bytes} {es : List TimerEvent}

theorem timer_stack_address (e : Loaded l a) {j : Nat} (hj : j < 64) :
    ((buffers a).stackWrite .linuxRV).Contains
      ((buffers a).childSP .linuxRV - 64 + BitVec.ofNat 64 j) ∧
      ((buffers a).childSP .linuxRV - 64 + BitVec.ofNat 64 j).toNat < ((buffers a).frameBase .linuxRV).toNat := by
  let st := timerStack .linuxRV (buffers a)
  have valid : st.Valid := Nat.le_trans (timer_stack e.geometry).2.1.2 e.geometry.write_valid
  have b : st.base = (buffers a).childSP .linuxRV - 64 := by rfl
  have size : st.size = 64 := by rfl
  rw [← b]
  exact timer_below e.geometry (offset_in valid (show inside st st.base st.size from
    ⟨Nat.le_refl _,Nat.le_refl _⟩) (by rw [size];omega))

theorem TimerResult.effect (r : TimerResult h e u m es t)
    (v : View (buffers a) (arena a s) m) :
    View (buffers a) (arena a t) (rearm m (connIndex (bytes a a.initial) (buffers a))) := by
  let value := (SetLossTimer.RFC9002.reference (timerInput m (connIndex (bytes a a.initial) (buffers a)))).2
  have f := a.input.connField 2304 (by decide) (by decide)
  rcases r.output with ⟨_,_,_,before,outside,stored,_⟩
  let q : RAMMachine := before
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

    have safe : ¬ (timerCall h e u).privateBytes (a.physical addr).toNat := by
      rintro ⟨j,hj,eq⟩
      have stk := timer_stack_address e hj
      have eqv := child_unique e (.inl hit) (BitVec.eq_of_toNat_eq eq)
      exact e.geometry.stateApart addr hit (eqv.symm ▸ stack_in stk.1)
    have eq := outside.outside _ safe
    change before.mem[(a.physical addr).toNat]? = s.mem[(a.physical addr).toNat]? at eq
    change UInt8.ofBitVec (mappedRead a.physical before addr) = UInt8.ofBitVec (mappedRead a.physical s addr)
    unfold mappedRead
    rw [eq]
  have eq := (bytes_mem_congr (a:=a) (s:=t)
    (t:=patch before (a.physical (connection a + lossTimerOffset)) 8 value) stored).trans
      (written_shift e f before value)
  have result := word_effect (s:=q) (t:=t) same e f value eq
  rw [word_bytes] at result
  exact result

end Quic.DiscardSpace.Machine.RISCV64
