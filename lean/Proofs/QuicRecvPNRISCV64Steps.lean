import Proofs.QuicRecvPNRISCV64Decode
import Proofs.RISCV64WordRAM

noncomputable section

namespace Quic.RecvPN.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Linked (addr retPC)

set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

structure Step (l : Load .linuxRV) (g : Guest) (s : RAMMachine) (i : instruction)
    (e : Access) (t : RAMMachine) : Prop where
  pc : s.regs.get? .PC = some e.pc
  inside : e.pc ∈ sites l
  notReturned : e.pc ≠ retPC l
  retires : fetchedStep.run s = .ok (some (i,e)) t

inductive Fragment (l : Load .linuxRV) (g : Guest) :
    RAMMachine → List Access → List Call → RAMMachine → Prop where
  | nil (s : RAMMachine) : Fragment l g s [] [] s
  | cons {s t u i e es cs} :
      Step l g s i e t → Fragment l g t es cs u →
      Fragment l g s (e :: es) (callsAt l g i e t ++ cs) u

theorem Step.fragment {l g s i e t} (p : Step l g s i e t) :
    Fragment l g s [e] (callsAt l g i e t) t := by
  simpa only [List.append_nil] using Fragment.cons p (.nil t)

theorem Fragment.append {l g s t u es fs cs ds}
    (f : Fragment l g s es cs t) (k : Fragment l g t fs ds u) :
    Fragment l g s (es ++ fs) (cs ++ ds) u := by
  induction f with
  | nil => exact k
  | cons p _ ih =>
    rw [List.cons_append, List.append_assoc]
    exact .cons p (ih k)

theorem Fragment.finish {l g s t es cs} (f : Fragment l g s es cs t)
    (exit : t.regs.get? .PC = some (retPC l)) : Executes l g s es cs t := by
  induction f with
  | nil => exact .done _ exit
  | cons p _ ih => exact .next p.pc p.inside p.notReturned p.retires (ih exit)

theorem frameRefl (g : Guest) : CallFrame g g.machine := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem framePut {g : Guest} {m : RAMMachine} (frame : CallFrame g m)
    (r : Register) (data : RegisterType r) (scratch : Transient r) : CallFrame g (put m r data) := by
  refine ⟨?_, frame.2⟩
  intro q keep
  have diff : q ≠ r := by
    intro eq
    subst q
    exact keep scratch
  rw [read_put_other _ _ _ _ diff]
  exact frame.1 q keep

def stage (s : RAMMachine) (pc : Address) (width : Nat) : RAMMachine :=
  put s .nextPC (addr pc width)

theorem stageFrame {g : Guest} {m : RAMMachine} (frame : CallFrame g m) (pc : Address) (width : Nat) :
    CallFrame g (stage m pc width) :=
  framePut frame .nextPC _ (Or.inl (Or.inr (Or.inl rfl)))

theorem finalFrame {g : Guest} {m : RAMMachine} (frame : CallFrame g m) (next : Address) :
    CallFrame g (put m .PC next) := framePut frame .PC _ (Or.inl (Or.inl rfl))

theorem frameWord {l : Load .linuxRV} {g : Guest} {m : RAMMachine} (loaded : Loaded l g)
    (frame : CallFrame g m) {ptr : Address} (grant : MayWrite g ptr) (word : Address) :
    CallFrame g (patchWord m (g.physicalAt ptr) word) := by
  have preserved := frame_patchWord g.protectedRAM m (g.physicalAt ptr) word (loaded.writableUnprotected ptr grant)
  exact ⟨fun r h => (frame.1 r h).trans (preserved.1 r (fun scratch => h (Or.inl scratch))),
    fun i h => (frame.2 i h).trans (preserved.2 i h)⟩

theorem compressedFrame {l : Load .linuxRV} {g : Guest} {m : RAMMachine} (loaded : Loaded l g)
    (frame : CallFrame g m) : (currentlyEnabled .Ext_Zca).run m = .ok true m := by
  apply zca_enabled
  rw [← frame.1 .misa (by simp [Transient, ScratchRegister])]
  exact loaded.misa

theorem landingFrame {l : Load .linuxRV} {g : Guest} {m : RAMMachine} (loaded : Loaded l g)
    (frame : CallFrame g m) : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m := by
  have misa : m.regs.get? .misa = some 0x800000000014112d#64 := by
    rw [← frame.1 .misa (by simp [Transient, ScratchRegister])]
    exact loaded.misa
  have sv : m.regs.get? .senvcfg = some 0#64 := by
    rw [← frame.1 .senvcfg (by simp [Transient, ScratchRegister])]
    exact loaded.supervisor
  have mc : m.regs.get? .menvcfg = some 0#64 := by
    rw [← frame.1 .menvcfg (by simp [Transient, ScratchRegister])]
    exact loaded.machineConfig
  have pr : m.regs.get? .cur_privilege = some .User := by
    rw [← frame.1 .cur_privilege (by simp [Transient, ScratchRegister])]
    exact loaded.mode
  exact landing_pads_disabled _ pr (user_landing_disabled _ misa sv mc)

def event (pc : Address) (width : Nat) (read write : Option (Address × Nat) := none) : Access :=
  ⟨pc, pc, if pc.toNat % 4 = 0 then 4 else width, read, write⟩

theorem retireStep {l : Load .linuxRV} {g : Guest}
    {s after : RAMMachine} {pc next : Address} {width : Nat} {i : instruction} {e : Access}
    (atPC : s.regs.get? .PC = some pc) (pcEvent : e.pc = pc)
    (inside : pc ∈ sites l) (notReturned : pc ≠ retPC l)
    (fetched : fetchDecode.run s = .ok (some (width,i)) s)
    (seen : (observed width i).run s = .ok e s)
    (effect : (scalar i).run (stage s pc width) = .ok (.Retire_Success ()) after)
    (atNext : after.regs.get? .nextPC = some next) :
    Step l g s i e (put after .PC next) := by
  have retire := retire_decoded scalar width i pc next atPC effect atNext
  refine ⟨pcEvent.symm ▸ atPC, pcEvent.symm ▸ inside, pcEvent.symm ▸ notReturned, ?_⟩
  simp only [fetchedStep, run_bind, fetched, seen, retire, if_true, run_pure]

end Quic.RecvPN.RISCV64
