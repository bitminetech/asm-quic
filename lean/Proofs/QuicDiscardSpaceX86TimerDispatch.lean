import Proofs.QuicDiscardSpaceX86TimerPeriod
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

open Quic.PTOPeriod (apart connectionSize)
open Quic.SetLossTimer (spaceFlightOffset spaceSentOffset lossTimerOffset)
open Quic.SetLossTimer.RFC9002 (readSlots)
open Quic.SetLossTimer.RFC9002.X86_64 (entryWorkspace EntryScan DispatchEntry ExecutionEntry
  probeSpace atIndex clockWord)

theorem TimerStart.timer_scan (h : TimerStart a s) (e : Loaded l a) (env : TimerEnv a u) :
    EntryScan u.load.base s := by
  have t := env.targets
  refine ⟨h.running,h.pc.trans (timer_target e u).1.symm,env.timer_live h,env.space_live h,
    env.timer_text.stack h e,env.space_text.stack h e,?_,t.space,t.continuation,t.branch,t.loop⟩
  rw [h.conn]
  intro i
  obtain ⟨j,f⟩ := a.input.timer_read (loss_slot_mem _ i)
  exact h.state_frame e (f.area e.geometry)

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

theorem TimerStart.dispatch (h : TimerStart a s) (e : Loaded l a) (env : TimerEnv a u) :
    DispatchEntry u.load.base {entryWorkspace s with rip := u.load.base + 78}
      a.readable a.writable a.executable := by
  let w := {entryWorkspace s with rip := u.load.base + 78}
  have t := env.targets
  have f := workspace_stack s (u.load.base + 78)
  have probe (i : Fin 3) (off : Address) (choice : off = spaceFlightOffset ∨ off = spaceSentOffset) :
      apart (probeSpace (atIndex w i) + off) 8 (timerBase s) 24 := by
    change apart (s.regs.rdi + Space.Registered.result (BitVec.ofNat 64 i.val) + off) 8 _ _
    rw [h.conn]
    obtain ⟨j,field⟩ := a.input.timer_read (probe_slot_mem _ i off choice)
    exact short_apart (h.state_frame e (field.area e.geometry))
  have direct (j : Nat) (fit : j+8 ≤ 2520) (al : j%8 = 0) :
      apart (s.regs.rdi + BitVec.ofNat 64 j) 8 (timerBase s) 24 := by
    rw [h.conn]
    exact short_apart (h.state_frame e ((a.input.connField j fit al).area e.geometry))
  refine ⟨h.running,rfl,env.timer_spilled h e,env.space_spilled h e,?_,
    h.period_entry e env false,h.period_entry e env true,?_,?_,?_,?_,?_,?_,
    t.space,t.spaceReturn,t.tryPto,t.skipPto,t.again,t.statusTarget,t.ready,t.addTarget,
    t.doneTarget,t.creditFallthrough,t.commit⟩
  · rw [f];exact short_apart (env.space_text.stack h e)
  · rw [f];exact fun i => probe i _ (.inl rfl)
  · rw [f];exact fun i => probe i _ (.inr rfl)
  · rw [f];exact direct 72 (by decide) (by decide)
  · rw [f];exact direct 856 (by decide) (by decide)
  · rw [f];exact direct 16 (by decide) (by decide)
  · rw [f,clockWord s w rfl (fun _ _ _ _ _ => rfl),h.now]
    exact short_apart (h.state_frame e (a.input.clock.area e.geometry))

theorem TimerStart.deadline_stack (h : TimerStart a s) (e : Loaded l a) :
    apart (s.regs.rsp - 32) 40 (s.regs.rdi + lossTimerOffset) 8 := by
  rw [h.conn]
  have f := a.input.connField 2304 (by decide) (by decide)
  have area := f.area e.geometry
  have st := (timer_stack e.geometry).2.1
  have base : (timerStack os.profile (buffers a)).base = s.regs.rsp - 64 := by
    rw [h.sp_eq]; cases os <;> rfl
  have size : (timerStack os.profile (buffers a)).size = 72 := by cases os <;> rfl
  have eq : s.regs.rsp - 32 = (timerStack os.profile (buffers a)).base + BitVec.ofNat 64 32 := by
    rw [base]; bv_omega
  rw [eq]
  intro i hi j hj bad
  rw [BitVec.add_assoc,← BitVec.ofNat_add] at bad
  have hit := offset_in e.geometry.write_valid st (show 32+i < (timerStack os.profile (buffers a)).size by omega)
  exact e.geometry.stateApart _ (offset_in e.geometry.stateValid area hj) (bad ▸ stack_in hit)

theorem TimerStart.timer_entry (h : TimerStart a s) (e : Loaded l a) (env : TimerEnv a u) :
    ExecutionEntry u.load.base s a.readable a.writable a.executable := by
  refine ⟨h.timer_scan e env,h.dispatch e env,h.conn_frame e,env.period_live h,
    env.period_text.stack h e,?_,?_,h.deadline_stack e,?_⟩
  · rw [h.now];exact h.state_frame e (a.input.clock.area e.geometry)
  · rw [h.conn];exact env.timer_text.deadline e
  · rw [h.link,← (timer_target e u).2];exact env.targets.resume

theorem TimerStart.enter_timer (h : TimerStart a s) (e : Loaded l a) (env : TimerEnv a u) :
    SetLossTimer.RFC9002.X86_64.Admitted (timerCall h e u) := by
  refine h.admit_timer e env.image ?_ (h.timer_entry e env)
  have eq : fetchImage os.profile = x86Image := by cases os <;> rfl
  rw [eq]
  simpa only [buffers,e.caller] using e.wrapperImage

end Quic.DiscardSpace.Machine.X86_64
