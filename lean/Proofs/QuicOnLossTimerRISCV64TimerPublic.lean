import Proofs.QuicOnLossTimerRISCV64TimerBack
import Proofs.QuicOnLossTimerTimerInputs
import Expected.QuicOnLossTimerRISCV64TimerEnv
import Expected.QuicOnLossTimerRISCV64TimerRun

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine}


open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : ArmSite} {u : TimerPlacement a.calls k}

theorem timer_plan (target : SetLossTimer.RFC9002.RISCV64.OS) :
    SetLossTimer.RFC9002.Registered.PublicSchedule (SetLossTimer.RFC9002.RISCV64.registered target) := by
  cases target
  · exact SetLossTimer.RFC9002.RISCV64.linux_baseline_equal.publicControlAndAddresses


abbrev TimerEvents := List TimerEvent

def TimerEventsFor (a : Invocation) (k : ArmSite) (m : Bytes) (es : TimerEvents) : Prop :=
  ∃ (l : Load .linuxRV) (s t : RAMMachine) (h : TimerStart a k s) (e : Loaded l a)
    (u : TimerPlacement a.calls k), TimerEnv a u ∧ View a.b (bytes a s) m ∧ TimerResult h e u m es t

theorem TimerEventsFor.unique {b : Invocation} {m n : Bytes} {es fs : TimerEvents}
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
  have stack := congrArg (fun p : Buffers => p.childSP .linuxRV) frameEq
  have base := (u.base e.bound).trans
    ((congrArg (fun p : Buffers => p.child .timer) frameEq).trans (u'.base e'.bound).symm)
  refine timer_plan .linux (timerCall h e u) (timerCall g e' u')
    (h.enter_timer e env) (g.enter_timer e' env') ?_ es fs r.plan r'.plan
  exact ⟨cfg,base,stack,port,clock⟩

end Quic.OnLossTimer.RISCV64
