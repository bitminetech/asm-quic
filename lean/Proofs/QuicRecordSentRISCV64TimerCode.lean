import Proofs.QuicRecordSentRISCV64TimerCall

noncomputable section
namespace Quic.RecordSent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

theorem timer_stack_address (e : Loaded load a) {j : Nat} (hj : j < 64) :
    (a.b.scratch .linuxRV).Contains
      (a.b.childSP .linuxRV - 64 + BitVec.ofNat 64 j) ∧
      (a.b.childSP .linuxRV - 64 + BitVec.ofNat 64 j).toNat < (a.b.fp .linuxRV).toNat := by
  let st := timerStack .linuxRV a.b
  have valid : st.Valid := Nat.le_trans (timer_stack e.geometry).2.1.2 e.geometry.scratch
  have b : st.base = a.b.childSP .linuxRV - 64 := by rfl
  have size : st.size = 64 := by rfl
  rw [← b]
  exact timer_below e.geometry (offset_in valid (show inside st st.base st.size from
    ⟨Nat.le_refl _,Nat.le_refl _⟩) (by rw [size];omega))

open Quic.RISCV64.WordRAM
open Quic.SetLossTimer (lossTimerOffset)
open Quic.SetLossTimer.RFC9002 (readSlots)
open Quic.SetLossTimer.RFC9002.RISCV64 (Projects ByteAddress ABIExecutionAccess PhysicalAccess)

theorem TimerReady.snapshot (h : TimerReady a s) (e : Loaded load a)
    (v : Address) (hit : v ∈ (a.b.state + 208) :: readSlots (a.b.conn a.x)) :
    OrdinaryRead (mapping a s) s v 8 (.Load .Data) ∧ Projects (mapping a s) s v (a.physical v) := by
  have field : ∃ i, Field a.b v i := by
    rcases List.mem_cons.mp hit with rfl|slot
    · exact ⟨_,e.input.clockField e.geometry⟩
    · exact e.input.timer_read e.geometry slot
  obtain ⟨i,f⟩ := field
  have fit := f.hit
  have aligned := f.aligned
  obtain ⟨tr,rd,_⟩ := e.reads s h.held.frame.1.platform v 8 ⟨by decide,aligned,.inr (.inl fit)⟩
  refine ⟨⟨a.physical v,tr,rd⟩,?_⟩
  intro j hj
  rw [← e.writeLinear v 8 ⟨by decide,aligned,.inl fit⟩ j hj]
  have present := h.held.frame.1.retains _ (e.backed _ (offset_in e.geometry.state fit hj))
  unfold mapping mappedRead
  dsimp only
  cases eq : s.mem[(a.physical (v + BitVec.ofNat 64 j)).toNat]? with
  | none => rw [eq] at present; contradiction
  | some b => rfl

theorem timer_writable (e : Loaded load a) :
    canWrite a.b (a.b.conn a.x + lossTimerOffset) 8 :=
  let f := e.input.connField e.geometry (d := 2304) (by decide) (by decide)
  ⟨by decide,f.aligned,.inl (f.hit)⟩

theorem TimerReady.timer_store (h : TimerReady a s) (e : Loaded load a) :
    OrdinaryWordWrite s (a.b.conn a.x + lossTimerOffset) (a.physical (a.b.conn a.x + lossTimerOffset)) := by
  exact e.words _ h.held.frame.1.platform _ (timer_writable e)

theorem timer_region_data (e : Loaded load a) {r : Region}
    (hr : r ∈ [Region.mk (a.b.conn a.x) PTOPeriod.connectionSize,Region.mk (a.b.state + 208) 8])
    {v} (mem : r.Contains v) : a.b.arena.Contains v := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl
  · have fit := e.input.connArea e.geometry
    exact ⟨Nat.le_trans fit.1 mem.1,Nat.lt_of_lt_of_le mem.2 fit.2⟩
  · have fit := (e.input.clockField e.geometry).hit
    exact ⟨Nat.le_trans fit.1 mem.1,Nat.lt_of_lt_of_le mem.2 fit.2⟩

theorem TimerReady.timer_distinct (h : TimerReady a s) (e : Loaded load a)
    (r : Region)
    (hr : r ∈ [Region.mk (a.b.conn a.x) PTOPeriod.connectionSize,Region.mk (a.b.state + 208) 8])
    (v) (mem : r.Contains v) :
    ¬ (timerCall h e).privateBytes (a.physical v).toNat ∧
      (∀ i < 8, (a.physical v).toNat = ByteAddress (timerCall h e).out i →
        v = a.b.conn a.x + lossTimerOffset + BitVec.ofNat 64 i) := by
  have hit := timer_region_data e hr mem
  constructor
  · rintro ⟨j,hj,eq⟩
    let st := timerStack .linuxRV a.b
    have valid : st.Valid := Nat.le_trans (timer_stack e.geometry).2.1.2 e.geometry.scratch
    have fit : inside st st.base 64 := ⟨Nat.le_refl _,Nat.le_refl _⟩
    have stk := timer_below e.geometry (offset_in valid fit hj)
    have fits : inside a.b.arena v 1 := ⟨hit.1,hit.2⟩
    have same : v = (timerStack .linuxRV a.b).base + BitVec.ofNat 64 j := by
      have z := e.writeInjective v ((timerStack .linuxRV a.b).base + BitVec.ofNat 64 j) 1
        ⟨.inl rfl,Nat.mod_one _,.inl fits⟩ 0 (by decide)
      simp only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at z
      exact z (BitVec.eq_of_toNat_eq eq)
    exact e.geometry.stateApart (r := a.b.stack .linuxRV) (by simp) v hit (same.symm ▸ submem (Geometry.scratchStack .linuxRV a.b) stk.1)
  · intro i hi eq
    apply Eq.symm
    apply e.writeInjective _ _ _ (timer_writable e) i hi
    rw [e.writeLinear _ _ (timer_writable e) i hi]
    exact BitVec.eq_of_toNat_eq eq.symm

end Quic.RecordSent.RISCV64
