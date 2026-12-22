import Expected.QuicOnAckARM64TimerPublic
import Proofs.QuicOnAckARM64TimerEffect
import Proofs.QuicOnAckTimerInputs
import Expected.QuicOnAckARM64TimerEnv
import Expected.QuicOnAckARM64TimerRun

namespace Quic.OnAck.ARM64

open Arm64
open Quic.Baseline Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

open Quic.StreamFree.Registered (readsImage)
open Quic.OnLossTimer.Registered (timer_slot timer_slots publicSlots public_slot_bounds match_public)
open Quic.TPWrite.ARM64 (read_word)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Arm64.State}

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {u : TimerPlacement a.calls}

theorem timer_plan (target : SetLossTimer.RFC9002.ARM64.OS) :
    SetLossTimer.RFC9002.Registered.PublicSchedule (SetLossTimer.RFC9002.ARM64.registered target) := by
  cases target
  · exact SetLossTimer.RFC9002.ARM64.linux_baseline_equal.publicControlAndAddresses
  · exact SetLossTimer.RFC9002.ARM64.windows_baseline_equal.publicControlAndAddresses
  · exact SetLossTimer.RFC9002.ARM64.macos_baseline_equal.publicControlAndAddresses

def TimerEventsFor (a : Invocation os) (m : Bytes) (es : TimerEvents) : Prop :=
  ∃ (l : Load os.profile) (s t : Arm64.State) (h : TimerStart a s) (e : Loaded l a)
    (u : TimerPlacement a.calls), TimerEnv a u ∧ View a.b (bytes s.mem) m ∧ TimerResult h e u m es t

theorem TimerEventsFor.unique {b : Invocation os} {m n : Bytes} {es fs : TimerEvents}
    (left : TimerEventsFor a m es) (right : TimerEventsFor b n fs)
    (frameEq : a.b = b.b)
    (agree : ∀ p ∈ a.b.clock :: SetLossTimer.RFC9002.readSlots a.b.connection,
      wordAt m p = wordAt n p) : es = fs := by
  obtain ⟨l,s,_,h,e,u,env,v,r⟩ := left
  obtain ⟨l',t,_,g,e',u',env',v',r'⟩ := right
  have same : timers a.b m = timers b.b n := by
    rw [← frameEq]
    apply match_public _ _ _ _ (agree _ List.mem_cons_self)
    intro i hi
    apply agree
    rw [timer_slots]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,hi,rfl⟩)
  have cfg := (h.config e u v).trans (same.trans (g.config e' u' v').symm)
  have port := congrArg Buffers.connection frameEq
  have clock := congrArg Buffers.clock frameEq
  have stack := congrArg (fun p : Buffers => childSP os.profile p) frameEq
  have base := (u.base e.located e.link).trans
    ((congrArg (fun p : Buffers => p.child .timer) frameEq).trans (u'.base e'.located e'.link).symm)
  refine timer_plan (timerOS os) (timerCall h e u) (timerCall g e' u')
    (h.enter_timer e env) (g.enter_timer e' env') ?_ es fs r.plan r'.plan
  have text := (timer_base u).trans (base.trans (timer_base u').symm)
  have sp := h.sp_eq.trans (stack.trans g.sp_eq.symm)
  exact ⟨cfg,text,sp,h.args.1.trans (port.trans g.args.1.symm),h.args.2.trans (clock.trans g.args.2.symm)⟩

end Quic.OnAck.ARM64
