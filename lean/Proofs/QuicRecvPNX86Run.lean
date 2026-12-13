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

inductive ResultMemory {os : OS} (l : Load os.profile) (g : Guest) : List Access → List Call → Cpu → Prop where
  | rejected {s : Cpu} (count : 12 < (machineCount g).toNat)
      (status : s.regs.rax = 2) (memory : s.mem = localPointers g) : ResultMemory l g (countEvents l.actualEntry g ++ rejectedEvents l.actualEntry ++
        exitEvents l.actualEntry g.machine) [] s
  | recorded {s prep : Cpu} {core : Mem} {body : List Access} {cs : List Call} (legal : (machineCount g).toNat ≤ 12)
      (prepared : FrameOnly g.machine prep.mem) (action : BodyMemory g l (bodyAction g) prep core body cs)
      (status : s.regs.rax = 0)
      (mem : s.mem = core.writeSize .q g.layout.seen.base (if actionSeen (bodyAction g) then 1 else 0)) :
      ResultMemory l g (startEvents l.actualEntry g ++ scanEvents l.actualEntry g 0 (machineCount g).toNat ++
        body ++ publishEvents l.actualEntry (bodyStack g) g.layout.seen.base (actionSeen (bodyAction g)) ++
        exitEvents l.actualEntry g.machine) cs s

theorem rejectExecution {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    (rejected : 12 < (machineCount g).toNat) :
    ∃ es t, Executes l g.machine es [] t ∧ ReturnABI l g t ∧ ResultMemory l g es [] t ∧ es.length ≤ 512 := by
  obtain ⟨_, q, entry, entryLen, qpc, live, stack, _, _, _, mem, entryTrace⟩ := checkedCount loaded
  rw [if_pos rejected] at qpc
  have ready : BodyReady g q := ⟨live, (FrameOnly.working (mem.symm ▸ localPointersFrame loaded)),
    mem.symm ▸ savedAtEntry loaded, stack⟩
  obtain ⟨_, b, check, exit, status, bmem, checkLen, checkTrace⟩ := rejectReady loaded ready qpc
  obtain ⟨_, t, tail, tailLen, pc, running, sp, saved, code, bytes, tailTrace⟩ := finishExit loaded exit
  exact ⟨_, t, ((entry.append check).append tail).finish pc, ⟨pc, running, sp, saved⟩,
    by rw [entryTrace, checkTrace, tailTrace]; exact .rejected rejected (code.trans status) (bytes.trans (bmem.trans mem)), by simp [List.length_append, entryLen, checkLen, tailLen]⟩

theorem recordExecution {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    (legal : (machineCount g).toNat ≤ 12) :
    ∃ es cs t, Executes l g.machine es cs t ∧ ReturnABI l g t ∧ ResultMemory l g es cs t ∧ es.length ≤ 512 ∧ cs.length ≤ 1 := by
  obtain ⟨_, s, prologue, proLen, head, proTrace⟩ := startScan loaded legal
  obtain ⟨_, q, scanned, scanLen, result, scanTrace⟩ := walk loaded legal (i := 0) (fuel := (machineCount g).toNat) (by simp) head
  obtain ⟨_, calls, u, body, ready, pc, mem, bodyLen, callLen⟩ := executeAction loaded legal result
  obtain ⟨_, v, tail, exit, status, bytes, tailLen, tailTrace⟩ := publishSeen loaded (actionSeen (bodyAction g)) ready pc
  obtain ⟨_, t, epilogue, epiLen, ret, running, sp, saved, code, final, epiTrace⟩ := finishExit loaded exit
  have whole := ((((prologue.append scanned).append body).append tail).append epilogue).finish ret
  simp only [List.nil_append, List.append_nil] at whole
  refine ⟨_, calls, t, whole, ⟨ret, running, sp, saved⟩,
    by rw [proTrace, scanTrace, tailTrace, epiTrace]
       exact .recorded legal result.bounded mem (code.trans status) (final.trans bytes), ?_, callLen⟩
  simp only [List.length_append, proLen, epiLen]
  omega

theorem executeReceiver {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g) :
    ∃ es cs t, Executes l g.machine es cs t ∧ ReturnABI l g t ∧ ResultMemory l g es cs t ∧ es.length ≤ 512 ∧ cs.length ≤ 1 := by
  by_cases legal : (machineCount g).toNat ≤ 12
  · exact recordExecution loaded legal
  · obtain ⟨es, t, ran, abi, mem, bound⟩ := rejectExecution loaded (by omega)
    exact ⟨es, [], t, ran, abi, mem, bound, by decide⟩

end Quic.RecvPN.X86_64
