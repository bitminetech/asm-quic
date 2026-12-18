import Proofs.QuicRecordSentX86TimerData

namespace Quic.RecordSent.X86_64

open X86
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
open Quic.DiscardSpace.Registered (timer_slots)
open Quic.HeapFree.X86_64 (ambient)
open Quic.PTOPeriod (apart extent connectionSize smoothOffset varianceOffset delayOffset countOffset)
open Quic.SetLossTimer.RFC9002 (readSlots)
open Quic.SetLossTimer.RFC9002.X86_64 (periodFrame periodAt periodContinuation
  entryWorkspace PeriodEntry ptoBase)

theorem Loaded.timerTargets (env : Loaded load a) :
    DiscardSpace.Machine.X86_64.TimerTargets a.calls.timer.base a.calls.timer.ret := by
  rw [← env.located.timer,← env.located.resume]
  exact env.targets

theorem Loaded.periodExec (env : Loaded load a) :
    ∀ i < PTOPeriodUncapped.X86_64.byteImage.length,
    let v := ptoBase a.calls.timer.base + BitVec.ofNat 64 i
    a.executable v ∧ canonical v = true := by
  rw [env.periodPos]
  intro i hi
  refine env.executable _ ⟨a.b.periodCode,by simp [Buffers.images],?_⟩
  exact offset_in (env.geometry.executable (r := a.b.periodCode) (by simp [Buffers.images]))
    (show inside a.b.periodCode a.b.period 192 from ⟨Nat.le_refl _,Nat.le_refl _⟩)
    (Nat.lt_of_lt_of_le hi (by decide))

abbrev timerBase (s : Cpu) := SetLossTimer.RFC9002.X86_64.timerStack s

theorem TimerReady.period_stack (h : TimerReady a s) (e : Loaded load a) :
    let f := timerBase s
    f.toNat + 8 ≤ 2^64 ∧ f.toNat % 16 = 8 ∧
    inside (a.b.scratch os.profile) f 8 := by
  obtain ⟨inside,eq,limit⟩ := h.timer_slot_fit e (i := 0) (by decide)
  have align := h.timer_align e
  have room : 64 ≤ s.regs.rsp.toNat := by
    rw [h.sp_eq];cases os <;> exact (timer_stack e.geometry).1
  simp only [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero,Nat.add_zero] at inside eq limit
  refine ⟨limit,?_,inside⟩
  unfold timerBase
  rw [eq]
  omega

theorem TimerReady.conn_frame (h : TimerReady a s) (e : Loaded load a) :
    apart s.regs.rdi connectionSize (timerBase s) 64 := by
  rw [h.input]
  exact h.state_frame e (e.input.connArea e.geometry)

theorem TimerReady.conn_words (h : TimerReady a s) (e : Loaded load a) :
    ∀ off ∈ [smoothOffset,varianceOffset,delayOffset,countOffset],
    canonical (s.regs.rdi + off) = true ∧
      ∀ i < 8, a.readable (s.regs.rdi + off + BitVec.ofNat 64 i) := by
  rw [h.input]
  intro off hit
  have slot : a.b.conn a.x + off ∈ readSlots (a.b.conn a.x) := by
    rw [timer_slots]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl
    · exact List.mem_map.mpr ⟨2272,by decide,rfl⟩
    · exact List.mem_map.mpr ⟨2280,by decide,rfl⟩
    · exact List.mem_map.mpr ⟨2096,by decide,rfl⟩
    · exact List.mem_map.mpr ⟨2296,by decide,rfl⟩
  obtain ⟨i,f⟩ := e.input.timer_read e.geometry slot
  have area := f.hit
  exact ⟨(e.readable _ (.inr (.inl ⟨area.1,Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 8)) area.2⟩))).2,
    fun j hj => (e.readable _ (.inr (.inl (offset_in e.geometry.state area hj)))).1⟩

theorem short_apart {b f : Address} {n : Nat} (w : apart b n f 64) :
    apart b n f 24 := fun i hi j hj => w i hi j (by omega)

theorem workspace_stack (s : Cpu) (pc : Address) :
    periodFrame {entryWorkspace s with rip := pc} = timerBase s := by
  change s.regs.rsp - 56 - 8 = s.regs.rsp - 64
  bv_omega

theorem TimerReady.period_entry (h : TimerReady a s) (e : Loaded load a) (env : Loaded load a)
    (anti : Bool) :
    PeriodEntry a.calls.timer.base anti {entryWorkspace s with rip := periodAt a.calls.timer.base anti 0}
      a.readable a.writable a.executable := by
  have f := workspace_stack s (periodAt a.calls.timer.base anti 0)
  have st := h.period_stack e
  have ip : s.regs.rsp - 56 = timerBase s + BitVec.ofNat 64 8 := by
    change s.regs.rsp - 56 = s.regs.rsp - 64 + 8
    bv_omega
  have op : s.regs.rsp - 56 + 8 = timerBase s + BitVec.ofNat 64 16 := by
    change s.regs.rsp - 56 + 8 = s.regs.rsp - 64 + 16
    bv_omega
  have ia : inside (a.b.scratch os.profile) (s.regs.rsp - 56) 8 := by
    rw [ip];exact (h.timer_slot_fit e (i:=8) (by decide)).1
  have oa : inside (a.b.scratch os.profile) (s.regs.rsp - 56 + 8) 8 := by
    rw [op];exact (h.timer_slot_fit e (i:=16) (by decide)).1
  have canonicalSlot (v : Address) (area : inside (a.b.scratch os.profile) v 8) :
      canonical v = true :=
    (e.writable _ (.inr ⟨area.1,Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 8)) area.2⟩)).2
  refine ⟨h.held.live,rfl,env.timer_spilled h e,env.period_spilled h e,?_,?_,?_,
    env.timerTargets.target,env.timerTargets.periodReturn anti,?_,fun i hi => (env.periodExec i hi).1,
    fun i hi => (env.periodExec i hi).2,?_,?_,canonicalSlot _ ia,canonicalSlot _ oa,?_,?_,?_,?_,
    fun i hi => (e.readable _ (.inr (.inr (submem (Geometry.scratchStack os.profile a.b) (offset_in e.geometry.scratch ia hi))))).1,
    ?_,fun i hi => (e.writable _ (.inr (offset_in e.geometry.scratch oa hi))).1,h.conn_words e⟩
  · rw [f];exact short_apart (env.timer_text.stack h e)
  · rw [f];exact short_apart (env.period_text.stack h e)
  · rw [f];exact short_apart (h.conn_frame e)
  · have fit : (Region.mk (ptoBase a.calls.timer.base) 192).Valid := by
      rw [env.periodPos]
      exact env.geometry.executable (r := a.b.periodCode) (by simp [Buffers.images])
    exact Nat.le_trans (Nat.add_le_add_left
      (show PTOPeriodUncapped.X86_64.byteImage.length ≤ 192 by decide) _) fit
  · rw [f];exact st.1
  · rw [f];exact st.2.1
  · change extent s.regs.rdi connectionSize
    rw [h.input]
    exact (timerLease e.input e.geometry).connExtent
  · change extent (s.regs.rsp - 56) 8
    rw [ip];exact h.timer_slot_extent e (i:=8) (by decide) (by decide)
  · change extent (s.regs.rsp - 56 + 8) 8
    rw [op];exact h.timer_slot_extent e (i:=16) (by decide) (by decide)
  · exact (congrArg Prod.fst (show ambient s = ambient a.initial from h.held.ambient)).trans e.direction
  · rw [f]
    exact fun i hi => (e.readable _ (.inr (.inr (submem (Geometry.scratchStack os.profile a.b)
      (offset_in e.geometry.scratch st.2.2 hi))))).1

end Quic.RecordSent.X86_64
