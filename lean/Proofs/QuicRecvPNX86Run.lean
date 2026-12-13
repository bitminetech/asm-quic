import Proofs.QuicRecvPNX86Plan

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr retPC)

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

structure ReturnABI {os : OS} (l : Load os.profile) (g : Guest) (t : Cpu) : Prop where
  atCaller : t.rip = retPC l
  live : t.ms = none
  stack : t.regs.rsp = g.machine.regs.rsp + 8
  saved : ∀ r ∈ [GPR.rbx, .rbp, .r12, .r13, .r14, .r15], t.regs.get r = g.machine.regs.get r

inductive ResultMemory {os : OS} (l : Load os.profile) (g : Guest) : Cpu → Prop where
  | rejected {s : Cpu} (count : 12 < (machineCount g).toNat)
      (status : s.regs.rax = 2) (memory : s.mem = localPointers g) : ResultMemory l g s
  | recorded {s prep : Cpu} {core : Mem} (legal : (machineCount g).toNat ≤ 12)
      (prepared : FrameOnly g.machine prep.mem) (action : BodyMemory g l (bodyAction g) prep core)
      (status : s.regs.rax = 0)
      (mem : s.mem = core.writeSize .q g.layout.seen.base (if actionSeen (bodyAction g) then 1 else 0)) :
      ResultMemory l g s

theorem rejectExecution {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    (rejected : 12 < (machineCount g).toNat) :
    ∃ es t, Executes l g.machine es [] t ∧ ReturnABI l g t ∧ ResultMemory l g t := by
  obtain ⟨_, q, entry, _, qpc, live, stack, _, _, _, mem⟩ := checkedCount loaded
  rw [if_pos rejected] at qpc
  have ready : BodyReady g q := ⟨live, (FrameOnly.working (mem.symm ▸ localPointersFrame loaded)),
    mem.symm ▸ savedAtEntry loaded, stack⟩
  obtain ⟨_, b, check, exit, status, bmem⟩ := rejectReady loaded ready qpc
  obtain ⟨_, t, tail, _, pc, running, sp, saved, code, bytes⟩ := finishExit loaded exit
  exact ⟨_, t, ((entry.append check).append tail).finish pc, ⟨pc, running, sp, saved⟩,
    .rejected rejected (code.trans status) (bytes.trans (bmem.trans mem))⟩

theorem recordExecution {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    (legal : (machineCount g).toNat ≤ 12) :
    ∃ es cs t, Executes l g.machine es cs t ∧ ReturnABI l g t ∧ ResultMemory l g t := by
  obtain ⟨_, s, prologue, _, head⟩ := startScan loaded legal
  obtain ⟨_, q, scanned, _, result⟩ := walk loaded legal (i := 0) (fuel := (machineCount g).toNat) (by simp) head
  obtain ⟨_, calls, u, body, ready, pc, mem⟩ := executeAction loaded legal result
  obtain ⟨_, v, tail, exit, status, bytes⟩ := publishSeen loaded (actionSeen (bodyAction g)) ready pc
  obtain ⟨_, t, epilogue, _, ret, running, sp, saved, code, final⟩ := finishExit loaded exit
  have whole := ((((prologue.append scanned).append body).append tail).append epilogue).finish ret
  simp only [List.nil_append, List.append_nil] at whole
  exact ⟨_, calls, t, whole, ⟨ret, running, sp, saved⟩,
    .recorded legal result.bounded mem (code.trans status) (final.trans bytes)⟩

theorem executeReceiver {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g) :
    ∃ es cs t, Executes l g.machine es cs t ∧ ReturnABI l g t ∧ ResultMemory l g t := by
  by_cases legal : (machineCount g).toNat ≤ 12
  · exact recordExecution loaded legal
  · obtain ⟨es, t, ran, abi, mem⟩ := rejectExecution loaded (by omega)
    exact ⟨es, [], t, ran, abi, mem⟩

end Quic.RecvPN.X86_64
