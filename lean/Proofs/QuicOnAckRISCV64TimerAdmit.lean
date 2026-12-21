import Proofs.QuicOnAckRISCV64TimerCall
import Proofs.QuicOnAckTimerInputs
import Expected.QuicOnAckRISCV64TimerEnv
import Expected.QuicOnAckRISCV64TimerRun

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

open Quic.StreamFree.Registered (readsImage)
open Quic.OnLossTimer.Registered (timer_slot timer_slots publicSlots public_slot_bounds match_public)
open Quic.RISCV64.WordRAM

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine}


open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {u : TimerPlacement a.calls}



open Quic.RISCV64.WordRAM
open Quic.SetLossTimer (lossTimerOffset)
open Quic.SetLossTimer.RFC9002 (readSlots)
open Quic.SetLossTimer.RFC9002.RISCV64 (Projects ByteAddress ABIExecutionAccess PhysicalAccess)

/-- All state bytes have physical backing before the first instruction.
    No assumption is made about the value of a writable byte. -/
def StateBacked (a : Invocation) :=
  ∀ v, (buffers a).state.Contains v → (a.initial.mem[(a.physical v).toNat]?).isSome

theorem TimerStart.snapshot (h : TimerStart a s) (e : Loaded l a) (ram : StateBacked a)
    (v : Address) (hit : v ∈ (a.b.clock) :: readSlots a.b.connection) :
    OrdinaryRead (mapping a s) s v 8 (.Load .Data) ∧ Projects (mapping a s) s v (a.physical v) := by
  have field : inside a.b.state v 8 ∧ v.toNat % 8 = 0 := by
    rcases List.mem_cons.mp hit with rfl|slot
    · exact ⟨e.geometry.clockAccess,e.geometry.clockAligned⟩
    · exact e.geometry.timer_read slot
  obtain ⟨fit,aligned⟩ := field
  obtain ⟨tr,rd,_⟩ := e.reads s h.writes.platform v 8 ⟨by decide,aligned,.inl fit⟩
  refine ⟨⟨a.physical v,tr,rd⟩,?_⟩
  intro j hj
  rw [← e.writeLinear v 8 ⟨by decide,aligned,.inl fit⟩ j hj]
  have present := h.writes.retains _ (ram _ (offset_in e.geometry.state fit hj))
  unfold mapping mappedRead
  dsimp only
  cases eq : s.mem[(a.physical (v + BitVec.ofNat 64 j)).toNat]? with
  | none => rw [eq] at present; contradiction
  | some b => rfl

theorem timer_writable (e : Loaded l a) :
    canWrite (buffers a) (a.b.connection + lossTimerOffset) 8 :=
  ⟨by decide,e.geometry.connAligned (d := 2304) (by decide) (by decide),.inl e.geometry.timerWord⟩

theorem TimerStart.timer_store (h : TimerStart a s) (e : Loaded l a) :
    OrdinaryWordWrite s (a.b.connection + lossTimerOffset) (a.physical (a.b.connection + lossTimerOffset)) := by
  exact e.words _ h.writes.platform _ (timer_writable e)

theorem timer_region_data (e : Loaded l a) {r : Region}
    (hr : r ∈ [Region.mk a.b.connection PTOPeriod.connectionSize,Region.mk (a.b.clock) 8])
    {v} (mem : r.Contains v) : (buffers a).state.Contains v := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl
  · have fit := e.geometry.connRegion
    exact ⟨Nat.le_trans fit.1 mem.1,Nat.lt_of_lt_of_le mem.2 fit.2⟩
  · have fit := e.geometry.clockAccess
    exact ⟨Nat.le_trans fit.1 mem.1,Nat.lt_of_lt_of_le mem.2 fit.2⟩

theorem TimerStart.timer_distinct (h : TimerStart a s) (e : Loaded l a) (u : TimerPlacement a.calls)
    (r : Region)
    (hr : r ∈ [Region.mk a.b.connection PTOPeriod.connectionSize,Region.mk (a.b.clock) 8])
    (v) (mem : r.Contains v) :
    ¬ (timerCall h e u).privateBytes (a.physical v).toNat ∧
      (∀ i < 8, (a.physical v).toNat = ByteAddress (timerCall h e u).out i →
        v = a.b.connection + lossTimerOffset + BitVec.ofNat 64 i) := by
  have hit := timer_region_data e hr mem
  constructor
  · rintro ⟨j,hj,eq⟩
    let st := timerStack .linuxRV (buffers a)
    have valid : st.Valid := Nat.le_trans (timer_stack e.geometry).2.1.2 e.geometry.scratch
    have fit : inside st st.base 64 := ⟨Nat.le_refl _,Nat.le_refl _⟩
    have stk := timer_below e.geometry (offset_in valid fit hj)
    let b := st.base + BitVec.ofNat 64 j
    have cell : inside (a.b.scratch .linuxRV) b 1 :=
      ⟨stk.1.1,stk.1.2⟩
    have wr : canWrite a.b b 1 := ⟨by decide,Nat.mod_one _,.inr cell⟩
    have same : b = v := by
      have rel : a.physical b = a.physical v := BitVec.eq_of_toNat_eq eq.symm
      have id : b + BitVec.ofNat 64 0 = b := BitVec.add_zero _
      exact id.symm.trans (e.writeInjective _ _ _ wr 0 (by decide) (by rw [id,rel]))
    have stHit : (a.b.stack .linuxRV).Contains b := submem (Geometry.scratchStack _ _) stk.1
    exact (List.pairwise_cons.mp e.geometry.apart).1 (a.b.stack .linuxRV) (by simp) v hit (same ▸ stHit)
  · intro i hi eq
    apply Eq.symm
    apply e.writeInjective _ _ _ (timer_writable e) i hi
    rw [e.writeLinear _ _ (timer_writable e) i hi]
    exact BitVec.eq_of_toNat_eq eq.symm

theorem TimerStart.timer_entry_proof (h : TimerStart a s) (e : Loaded l a) (ram : StateBacked a)
    (img : TimerImage (buffers a) u (mappedRead a.physical s) a.executable)
    (platform : let q := timerCall h e u
      ∃ access : ABIExecutionAccess q.load.base q.stack q.conn q.clock q.cfg s,
        PhysicalAccess access q.out q.privateBytes) :
    SetLossTimer.RFC9002.RISCV64.Admitted (timerCall h e u) := by
  have im : readsImage (mappedRead a.physical s) a.b.entry (fetchImage .linuxRV) := by
    intro i hi
    have hit := e.geometry.site (d := i) hi
    have fixed := h.writes.platform.ram _ (e.protectedCode _ (.inl hit))
    rw [← e.wrapper i hi]
    unfold mappedRead
    erw [fixed];rfl
  obtain ⟨pc,ra⟩ := timer_target e u
  refine ⟨timer_geometry e img,h.bound e img im,?_,h.sp,h.conn,h.now,?_,
    h.snapshot e ram,h.timer_store e,e.writeLinear _ _ (timer_writable e),h.timer_distinct e u,platform⟩
  · exact h.pc.trans (congrArg some pc.symm)
  · exact (show s.regs.get? .x1 = some _ from h.link).trans (congrArg some ra.symm)

theorem TimerStart.enter_timer (h : TimerStart a s) (e : Loaded l a) (env : TimerEnv a u) :
    SetLossTimer.RFC9002.RISCV64.Admitted (timerCall h e u) := by
  obtain ⟨pc,ra⟩ := timer_target e u
  refine h.timer_entry_proof e env.backed (env.image s h.writes.platform) ?_
  apply env.platform s h.writes.platform (h.pc.trans (congrArg some pc.symm)) h.sp
    ((show s.regs.get? .x1 = some _ from h.link).trans (congrArg some ra.symm)) h.conn h.now
  intro i
  have init (r : Register) (hr : r ∈ [.x18,.x19,.x20]) :
      ∃ v, s.regs.get? r = some v := by
    apply Option.isSome_iff_exists.mp
    exact h.present r hr
  match i with
  | 0 => exact ⟨_,h.link⟩
  | 1 => exact init .x18 (by decide)
  | 2 => exact init .x19 (by decide)
  | 3 => exact init .x20 (by decide)
  | 4 => exact ⟨_,h.oldConn⟩

end Quic.OnAck.RISCV64
