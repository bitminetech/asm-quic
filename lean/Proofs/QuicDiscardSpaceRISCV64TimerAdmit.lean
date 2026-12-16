import Proofs.QuicDiscardSpaceRISCV64TimerCall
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

open Quic.RISCV64.WordRAM
open Quic.SetLossTimer (lossTimerOffset)
open Quic.SetLossTimer.RFC9002 (readSlots)
open Quic.SetLossTimer.RFC9002.RISCV64 (Projects ByteAddress ABIExecutionAccess PhysicalAccess)

/-- All state bytes have physical backing before the first instruction.
    No assumption is made about the value of a writable byte. -/
def StateBacked (a : Invocation) :=
  ∀ v, (buffers a).ram.Contains v → (a.initial.mem[(a.physical v).toNat]?).isSome

theorem TimerStart.snapshot (h : TimerStart a s) (e : Loaded l a) (ram : StateBacked a)
    (v : Address) (hit : v ∈ ((buffers a).state + 208) :: readSlots (connection a)) :
    OrdinaryRead (mapping a s) s v 8 (.Load .Data) ∧ Projects (mapping a s) s v (a.physical v) := by
  have field : ∃ i, Field (buffers a) v i := by
    rcases List.mem_cons.mp hit with rfl|slot
    · exact ⟨_,a.input.clock⟩
    · exact a.input.timer_read slot
  obtain ⟨i,f⟩ := field
  have fit := f.area e.geometry
  have aligned := f.aligned e.geometry
  obtain ⟨tr,rd,_⟩ := e.loads s h.fixed v 8 ⟨by decide,aligned,.inl fit⟩
  refine ⟨⟨a.physical v,tr,rd⟩,?_⟩
  intro j hj
  rw [← e.writeLinear v 8 ⟨by decide,aligned,.inl fit⟩ j hj]
  have present := h.fixed.retains _ (ram _ (offset_in e.geometry.stateValid fit hj))
  unfold mapping mappedRead
  dsimp only
  cases eq : s.mem[(a.physical (v + BitVec.ofNat 64 j)).toNat]? with
  | none => rw [eq] at present; contradiction
  | some b => rfl

theorem timer_writable (e : Loaded l a) :
    canWrite (buffers a) (connection a + lossTimerOffset) 8 :=
  let f := a.input.connField 2304 (by decide) (by decide)
  ⟨by decide,f.aligned e.geometry,.inl (f.area e.geometry)⟩

theorem TimerStart.timer_store (h : TimerStart a s) (e : Loaded l a) :
    OrdinaryWordWrite s (connection a + lossTimerOffset) (a.physical (connection a + lossTimerOffset)) := by
  have g := e.stores _ h.fixed _ _ (timer_writable e)
  obtain ⟨status,mode,st,priv,tr⟩ := e.translation s h.fixed
  exact ⟨g.trans,g.permit,g.data,g.unmasked,⟨status,st,priv⟩,(e.live _ h.fixed).1,mode,tr⟩

theorem timer_region_data (e : Loaded l a) {r : Region}
    (hr : r ∈ [Region.mk (connection a) PTOPeriod.connectionSize,Region.mk ((buffers a).state + 208) 8])
    {v} (mem : r.Contains v) : (buffers a).ram.Contains v := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl
  · have fit := a.input.connArea e.geometry
    exact ⟨Nat.le_trans fit.1 mem.1,Nat.lt_of_lt_of_le mem.2 fit.2⟩
  · have fit := a.input.clock.area e.geometry
    exact ⟨Nat.le_trans fit.1 mem.1,Nat.lt_of_lt_of_le mem.2 fit.2⟩

theorem TimerStart.timer_distinct (h : TimerStart a s) (e : Loaded l a) (u : TimerPlacement d)
    (r : Region)
    (hr : r ∈ [Region.mk (connection a) PTOPeriod.connectionSize,Region.mk ((buffers a).state + 208) 8])
    (v) (mem : r.Contains v) :
    ¬ (timerCall h e u).privateBytes (a.physical v).toNat ∧
      (∀ i < 8, (a.physical v).toNat = ByteAddress (timerCall h e u).out i →
        v = connection a + lossTimerOffset + BitVec.ofNat 64 i) := by
  have hit := timer_region_data e hr mem
  constructor
  · rintro ⟨j,hj,eq⟩
    let st := timerStack .linuxRV (buffers a)
    have valid : st.Valid := Nat.le_trans (timer_stack e.geometry).2.1.2 e.geometry.write_valid
    have fit : inside st st.base 64 := ⟨Nat.le_refl _,Nat.le_refl _⟩
    have stk := timer_below e.geometry (offset_in valid fit hj)
    have same := child_unique e (.inl hit) (BitVec.eq_of_toNat_eq eq)
    exact e.geometry.stateApart v hit (same.symm ▸ stack_in stk.1)
  · intro i hi eq
    apply Eq.symm
    apply e.writeInjective _ _ _ (timer_writable e) i hi
    rw [e.writeLinear _ _ (timer_writable e) i hi]
    exact BitVec.eq_of_toNat_eq eq.symm

theorem TimerStart.admit_timer (h : TimerStart a s) (e : Loaded l a) (ram : StateBacked a)
    (img : TimerImage (buffers a) u (mappedRead a.physical a.initial) (fun _ => True))
    (platform : let q := timerCall h e u
      ∃ access : ABIExecutionAccess q.load.base q.stack q.conn q.clock q.cfg s,
        PhysicalAccess access q.out q.privateBytes) :
    SetLossTimer.RFC9002.RISCV64.Admitted (timerCall h e u) := by
  have im := e.wrapperCode
  rw [← buffer_entry e] at im
  obtain ⟨pc,ra⟩ := timer_target e u
  refine ⟨timer_geometry e img,h.bound e img im,?_,h.sp_eq,h.conn,h.now,?_,
    h.snapshot e ram,h.timer_store e,e.writeLinear _ _ (timer_writable e),h.timer_distinct e u,platform⟩
  · exact h.pc.trans (congrArg some pc.symm)
  · exact (show s.regs.get? .x1 = some _ from h.link).trans (congrArg some ra.symm)

end Quic.DiscardSpace.Machine.RISCV64
