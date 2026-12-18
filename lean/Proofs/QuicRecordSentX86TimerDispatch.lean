import Proofs.QuicRecordSentX86TimerPeriod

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
open Quic.PTOPeriod (apart connectionSize)
open Quic.SetLossTimer (spaceFlightOffset spaceSentOffset lossTimerOffset)
open Quic.SetLossTimer.RFC9002 (readSlots)
open Quic.SetLossTimer.RFC9002.X86_64 (entryWorkspace EntryScan DispatchEntry ExecutionEntry
  probeSpace atIndex clockWord)

theorem TimerReady.timer_scan (h : TimerReady a s) (e : Loaded load a) (env : Loaded load a) :
    EntryScan a.calls.timer.base s := by
  have t := env.timerTargets
  refine ⟨h.held.live,h.pc.trans e.located.timer,env.timer_live h,env.space_live h,
    env.timer_text.stack h e,env.space_text.stack h e,?_,t.space,t.continuation,t.branch,t.loop⟩
  rw [h.input]
  intro i
  obtain ⟨j,f⟩ := e.input.timer_read e.geometry (loss_slot_mem _ i)
  exact h.state_frame e (f.hit)

theorem probe_slot_mem (conn : Address) (i : Fin 3) (off : Address)
    (choice : off = spaceFlightOffset ∨ off = spaceSentOffset) :
    conn + Space.Registered.result (BitVec.ofNat 64 i.val) + off ∈ readSlots conn := by
  rw [timer_slots,BitVec.add_assoc]
  rcases choice with rfl|rfl
  · match i with
    | 0 => exact List.mem_map.mpr ⟨832,by decide,rfl⟩
    | 1 => exact List.mem_map.mpr ⟨1328,by decide,rfl⟩
    | 2 => exact List.mem_map.mpr ⟨1824,by decide,rfl⟩
  · match i with
    | 0 => exact List.mem_map.mpr ⟨408,by decide,rfl⟩
    | 1 => exact List.mem_map.mpr ⟨904,by decide,rfl⟩
    | 2 => exact List.mem_map.mpr ⟨1400,by decide,rfl⟩

theorem TimerReady.dispatch (h : TimerReady a s) (e : Loaded load a) (env : Loaded load a) :
    DispatchEntry a.calls.timer.base {entryWorkspace s with rip := a.calls.timer.base + 78}
      a.readable a.writable a.executable := by
  let w := {entryWorkspace s with rip := a.calls.timer.base + 78}
  have t := env.timerTargets
  have f := workspace_stack s (a.calls.timer.base + 78)
  have probe (i : Fin 3) (off : Address) (choice : off = spaceFlightOffset ∨ off = spaceSentOffset) :
      apart (probeSpace (atIndex w i) + off) 8 (timerBase s) 24 := by
    change apart (s.regs.rdi + Space.Registered.result (BitVec.ofNat 64 i.val) + off) 8 _ _
    rw [h.input]
    obtain ⟨j,field⟩ := e.input.timer_read e.geometry (probe_slot_mem _ i off choice)
    exact short_apart (h.state_frame e (field.hit))
  have direct (j : Nat) (fit : j+8 ≤ 2520) (al : j%8 = 0) :
      apart (s.regs.rdi + BitVec.ofNat 64 j) 8 (timerBase s) 24 := by
    rw [h.input]
    exact short_apart (h.state_frame e ((e.input.connField e.geometry (d := j) fit al).hit))
  refine ⟨h.held.live,rfl,env.timer_spilled h e,env.space_spilled h e,?_,
    h.period_entry e env false,h.period_entry e env true,?_,?_,?_,?_,?_,?_,
    t.space,t.spaceReturn,t.tryPto,t.skipPto,t.again,t.statusTarget,t.ready,t.addTarget,
    t.doneTarget,t.creditFallthrough,t.commit⟩
  · rw [f];exact short_apart (env.space_text.stack h e)
  · rw [f];exact fun i => probe i _ (.inl rfl)
  · rw [f];exact fun i => probe i _ (.inr rfl)
  · rw [f];exact direct 72 (by decide) (by decide)
  · rw [f];exact direct 856 (by decide) (by decide)
  · rw [f];exact direct 16 (by decide) (by decide)
  · rw [f,clockWord s w rfl (fun _ _ _ _ _ => rfl),h.output]
    exact short_apart (h.state_frame e ((e.input.clockField e.geometry).hit))

theorem TimerReady.deadline_stack (h : TimerReady a s) (e : Loaded load a) :
    apart (s.regs.rsp - 32) 40 (s.regs.rdi + lossTimerOffset) 8 := by
  rw [h.input]
  have f := e.input.connField e.geometry (d := 2304) (by decide) (by decide)
  have area := f.hit
  have st := (timer_stack e.geometry).2.1
  have base : (timerStack os.profile a.b).base = s.regs.rsp - 64 := by
    rw [h.sp_eq]; cases os <;> rfl
  have size : (timerStack os.profile a.b).size = 72 := by cases os <;> rfl
  have eq : s.regs.rsp - 32 = (timerStack os.profile a.b).base + BitVec.ofNat 64 32 := by
    rw [base]; bv_omega
  rw [eq]
  intro i hi j hj bad
  rw [BitVec.add_assoc,← BitVec.ofNat_add] at bad
  have hit := offset_in e.geometry.scratch st (show 32+i < (timerStack os.profile a.b).size by omega)
  exact e.geometry.stateApart (r := a.b.stack os.profile) (by simp) _ (offset_in e.geometry.state area hj) (bad ▸ submem (Geometry.scratchStack os.profile a.b) hit)

theorem TimerReady.timer_entry (h : TimerReady a s) (e : Loaded load a) (env : Loaded load a) :
    ExecutionEntry a.calls.timer.base s a.readable a.writable a.executable := by
  refine ⟨h.timer_scan e env,h.dispatch e env,h.conn_frame e,env.period_live h,
    env.period_text.stack h e,?_,?_,h.deadline_stack e,?_⟩
  · rw [h.output];exact h.state_frame e ((e.input.clockField e.geometry).hit)
  · rw [h.input];exact env.timer_text.deadline e
  · rw [h.sp,h.link]
    have ret := env.targets.resume
    cases os <;> exact ret

end Quic.RecordSent.X86_64
