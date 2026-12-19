import Proofs.QuicOnLossTimerX86TimerBack
import Proofs.QuicOnLossTimerTimerInputs
import Expected.QuicOnLossTimerX86TimerEnv
import Expected.QuicOnLossTimerX86TimerRun

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : ArmSite} {u : TimerPlacement a.calls k}

theorem timer_plan (target : SetLossTimer.RFC9002.X86_64.OS) :
    SetLossTimer.RFC9002.Registered.PublicSchedule (SetLossTimer.RFC9002.X86_64.registered target) := by
  cases target
  · exact SetLossTimer.RFC9002.X86_64.linux_baseline_equal.publicControlAndAddresses
  · exact SetLossTimer.RFC9002.X86_64.windows_baseline_equal.publicControlAndAddresses
  · exact SetLossTimer.RFC9002.X86_64.macos_baseline_equal.publicControlAndAddresses


theorem timer_read_pair {m : Bytes} (h : TimerStart a k s) (e : Loaded l a)
    (v : View a.b (bytes s.mem) m) :
    ∀ p ∈ s.regs.rsi :: SetLossTimer.RFC9002.readSlots s.regs.rdi,
      s.mem.readSize .q p = wordAt m p := by
  rw [h.conn,h.now,timer_slots]
  intro p hp
  rcases List.mem_cons.mp hp with rfl|slot
  · rw [read_word _ _ (subvalid e.geometry.state e.geometry.clock)]
    exact (v.arena e.geometry (i := 208) rfl (by have := e.geometry.slot;omega) (by decide)).value
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp slot
    obtain ⟨size,al⟩ := public_slot_bounds hi
    rw [read_word _ _ (subvalid e.geometry.state (e.geometry.connWord size))]
    have span := e.geometry.slot
    have align := e.geometry.connAlign
    exact (v.arena e.geometry (i := a.b.conn + i)
      (by unfold Buffers.connection;rw [BitVec.ofNat_add,BitVec.add_assoc])
      (by omega) (by omega)).value

abbrev TimerEvents := List TimerEvent

def TimerEventsFor (a : Invocation os) (k : ArmSite) (m : Bytes) (es : TimerEvents) : Prop :=
  ∃ (l : Load os.profile) (s t : Cpu) (h : TimerStart a k s) (e : Loaded l a)
    (u : TimerPlacement a.calls k), TimerEnv a u ∧ View a.b (bytes s.mem) m ∧ TimerResult h e u m es t

theorem TimerEventsFor.unique {b : Invocation os} {m n : Bytes} {es fs : TimerEvents}
    (left : TimerEventsFor a k m es) (right : TimerEventsFor b k n fs)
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
  have stack := congrArg (fun p : Buffers => p.childSP os.profile) frameEq
  have base := (u.base e.bound).trans
    ((congrArg (fun p : Buffers => p.child .timer) frameEq).trans (u'.base e'.bound).symm)
  refine timer_plan (timerOS os) (timerCall h e u) (timerCall g e' u')
    (h.enter_timer e env) (g.enter_timer e' env') ?_ es fs r.plan r'.plan
  have text := (timer_base u).trans (base.trans (timer_base u').symm)
  have sp := h.sp_eq.trans (stack.trans g.sp_eq.symm)
  have conn := h.conn.trans (port.trans g.conn.symm)
  have now := h.now.trans (clock.trans g.now.symm)
  refine ⟨cfg,text,sp,conn,now,?_⟩
  intro p hp
  refine (timer_read_pair h e v p hp).trans ((agree p ?_).trans (timer_read_pair g e' v' p ?_).symm)
  · rw [← h.now,← h.conn];exact hp
  · rw [← now,← conn];exact hp

end Quic.OnLossTimer.X86_64
