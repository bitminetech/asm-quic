import Expected.QuicOnAckRISCV64TimerPublic
import Proofs.QuicOnAckRISCV64TimerEffect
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

theorem timer_plan (target : SetLossTimer.RFC9002.RISCV64.OS) :
    SetLossTimer.RFC9002.Registered.PublicSchedule (SetLossTimer.RFC9002.RISCV64.registered target) := by
  cases target
  · exact SetLossTimer.RFC9002.RISCV64.linux_baseline_equal.publicControlAndAddresses

def TimerEventsFor (a : Invocation) (m : Bytes) (es : TimerEvents) : Prop :=
  ∃ (l : Load .linuxRV) (s t : RAMMachine) (h : TimerStart a s) (e : Loaded l a)
    (u : TimerPlacement a.calls), TimerEnv a u ∧ View a.b (bytes a s) m ∧ TimerResult h e u m es t

theorem TimerEventsFor.unique {b : Invocation} {m n : Bytes} {es fs : TimerEvents}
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
  have stack := congrArg (fun p : Buffers => childSP .linuxRV p) frameEq
  have base := (u.base e.located e.link).trans
    ((congrArg (fun p : Buffers => p.child .timer) frameEq).trans (u'.base e'.located e'.link).symm)
  refine timer_plan .linux (timerCall h e u) (timerCall g e' u')
    (h.enter_timer e env) (g.enter_timer e' env') ?_ es fs r.plan r'.plan
  exact ⟨cfg,base,stack,port,clock⟩

end Quic.OnAck.RISCV64
