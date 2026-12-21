import Proofs.QuicOnAckX86TimerPeriod
import Proofs.QuicOnAckTimerInputs
import Expected.QuicOnAckX86TimerEnv
import Expected.QuicOnAckX86TimerRun
import Proofs.QuicSetLossTimerRFCX86_64Baseline
namespace Quic.OnAck.X86_64

open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

open Quic.StreamFree.Registered (readsImage)
open Quic.OnLossTimer.Registered (timer_slot timer_slots publicSlots public_slot_bounds match_public)
open Quic.TPWrite.X86_64 (read_word)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {u : TimerPlacement a.calls}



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
  obtain ⟨f,_⟩ := e.geometry.timer_read (loss_slot_mem _ i)
  exact h.state_frame e f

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
      apart (SetLossTimer.RFC9002.X86_64.probeSpace (atIndex w i) + off) 8 (timerBase s) 24 := by
    change apart (s.regs.rdi + Space.Registered.result (BitVec.ofNat 64 i.val) + off) 8 _ _
    rw [h.conn]
    obtain ⟨field,_⟩ := e.geometry.timer_read (probe_slot_mem _ i off choice)
    exact short_apart (h.state_frame e field)
  have direct (j : Nat) (fit : j+8 ≤ 2520) (al : j%8 = 0) :
      apart (s.regs.rdi + BitVec.ofNat 64 j) 8 (timerBase s) 24 := by
    rw [h.conn]
    exact short_apart (h.state_frame e (e.geometry.connHit fit (by decide)))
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
    exact short_apart (h.state_frame e (e.geometry.clockAccess))

theorem TimerStart.deadline_stack (h : TimerStart a s) (e : Loaded l a) :
    apart (s.regs.rsp - 32) 40 (s.regs.rdi + lossTimerOffset) 8 := by
  rw [h.conn]
  have area := e.geometry.timerWord
  have st := (timer_stack e.geometry).2.1
  have base : (timerStack os.profile (buffers a)).base = s.regs.rsp - 64 := by
    rw [h.sp_eq]; cases os <;> rfl
  have size : (timerStack os.profile (buffers a)).size = 72 := by cases os <;> rfl
  have eq : s.regs.rsp - 32 = (timerStack os.profile (buffers a)).base + BitVec.ofNat 64 32 := by
    rw [base]; bv_omega
  rw [eq]
  intro i hi j hj bad
  rw [BitVec.add_assoc,← BitVec.ofNat_add] at bad
  have hit := offset_in e.geometry.scratch st (show 32+i < (timerStack os.profile (buffers a)).size by omega)
  exact (List.pairwise_cons.mp e.geometry.apart).1 (a.b.stack os.profile) (by simp) _ (offset_in e.geometry.state area hj) (bad ▸ submem (Geometry.scratchStack _ _) hit)

theorem TimerStart.timer_entry (h : TimerStart a s) (e : Loaded l a) (env : TimerEnv a u) :
    ExecutionEntry u.load.base s a.readable a.writable a.executable := by
  refine ⟨h.timer_scan e env,h.dispatch e env,h.conn_frame e,env.period_live h,
    env.period_text.stack h e,?_,?_,h.deadline_stack e,?_⟩
  · rw [h.now];exact h.state_frame e (e.geometry.clockAccess)
  · rw [h.conn];exact env.timer_text.deadline e
  · rw [h.link,← (timer_target e u).2];exact env.targets.resume

theorem TimerStart.enter_timer (h : TimerStart a s) (e : Loaded l a) (env : TimerEnv a u) :
    SetLossTimer.RFC9002.X86_64.Admitted (timerCall h e u) := by
  refine h.timer_entry_proof e env.image ?_ (h.timer_entry e env)
  have eq : fetchImage os.profile = x86Image := by cases os <;> rfl
  rw [eq]
  have text := ((Framed.start a).text e).wrapper
  cases os <;> exact text


end Quic.OnAck.X86_64
