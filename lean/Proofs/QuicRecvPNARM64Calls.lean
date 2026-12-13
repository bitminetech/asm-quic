import Proofs.QuicRecvPNARM64Scan
import Proofs.QuicRecvPNLinked
import Models.QuicRangeInsertARM64
import Models.QuicRangeRemoveARM64

namespace Quic.RecvPN.ARM64

open Arm64 Baseline
open Quic.Put24.Contract (Load)
open Linked (addr retPC)

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

theorem insertWords : words Linked.insertARM = Quic.RangeInsert.ARM64.words := by decide +kernel
theorem removeWords : words Linked.removeARM = Quic.RangeRemove.ARM64.words := by decide +kernel

theorem bindInsertText {os : OS} {l : Load os.profile} {m : Memory}
    (image : HasImage (Linked.insertEntry l) (Linked.insertCode os.profile) m) :
    Quic.RangeInsert.ARM64.HasImage (Linked.insertEntry l) m := by
  cases os <;> exact image

theorem bindRemoveText {os : OS} {l : Load os.profile} {m : Memory}
    (image : HasImage (Linked.removeEntry l) (Linked.removeCode os.profile) m) :
    Quic.RangeRemove.ARM64.HasImage (Linked.removeEntry l) m := by
  cases os <;> exact image

def branchLink (s : State) (target : Address) : State :=
  (s.writeReg64 .lr (s.pc + 4)).setPC target

theorem blEval (p : Program) (s : State) (offset : Word) :
    p.evalInst (.bl offset) s = branchLink s (s.pc + offset) := rfl

theorem receiverBranchLink {os : OS} {l : Load os.profile} {s : State}
    (site : Fin 70) (ready : Ready l s) (pc : s.pc = addr l.actualEntry (4 * site.val))
    (offset : Word) (inst : instAt site = some (.bl offset)) :
    Fragment l s [plain l.actualEntry (4 * site.val)]
      (callsAt l (.bl offset) s (branchLink s (s.pc + offset))) (branchLink s (s.pc + offset)) := by
  have f := fetchRecv ready site pc inst
  have r := Fragment.step ready.2.1 (pc.symm ▸ ready.2.2 site) f (recvScalar site inst) (Fragment.done _)
  simpa only [blEval, observe, plain, pc, List.append_nil] using r

theorem insertTarget {os : OS} {l : Load os.profile} {s : State}
    (ready : Ready l s) (id : Linked.identity l) (pc : s.pc = addr l.actualEntry 220) :
    let t := branchLink s (Linked.insertEntry l)
    Fragment l s [plain l.actualEntry 220] (callsAt l (.bl 68) s t) t ∧
    t.readReg64 .lr = addr (Linked.insertCall l) 4 ∧
    t.pc = Linked.insertEntry l ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status := by
  have call : Linked.insertCall l = addr l.actualEntry 220 := by
    have fact : Linked.insertOffset os.profile = 220 := by cases os <;> decide +kernel
    simpa only [fact] using Linked.insertCallAt l id
  have off : Linked.displacement os.profile (Linked.recvCode os.profile).bytes
      (Linked.insertOffset os.profile) = 68#64 := by cases os <;> decide +kernel
  have target : s.pc + 68#64 = Linked.insertEntry l := by
    rw [pc, ← call, ← off]
    exact (Linked.loadedTarget l id).2.1
  have execution := receiverBranchLink ⟨55, by decide⟩ ready pc 68#64 (by decide +kernel)
  rw [target] at execution
  refine ⟨execution, ?_, rfl, rfl, rfl, rfl⟩
  simp [branchLink, State.writeReg64, State.setPC, State.readReg64, RegFile.read,
    RegFile.write, pc, call, addr]

theorem removeTarget {os : OS} {l : Load os.profile} {s : State}
    (ready : Ready l s) (id : Linked.identity l) (pc : s.pc = addr l.actualEntry 152) :
    let t := branchLink s (Linked.removeEntry l)
    Fragment l s [plain l.actualEntry 152] (callsAt l (.bl 264) s t) t ∧
    t.readReg64 .lr = addr (Linked.removeCall l) 4 ∧
    t.pc = Linked.removeEntry l ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status := by
  have call : Linked.removeCall l = addr l.actualEntry 152 := by
    have fact : Linked.removeOffset os.profile = 152 := by cases os <;> decide +kernel
    simpa only [fact] using Linked.removeCallAt l id
  have off : Linked.displacement os.profile (Linked.recvCode os.profile).bytes
      (Linked.removeOffset os.profile) = 264#64 := by cases os <;> decide +kernel
  have target : s.pc + 264#64 = Linked.removeEntry l := by
    rw [pc, ← call, ← off]
    exact (Linked.loadedTarget l id).2.2
  have execution := receiverBranchLink ⟨38, by decide⟩ ready pc 264#64 (by decide +kernel)
  rw [target] at execution
  refine ⟨execution, ?_, rfl, rfl, rfl, rfl⟩
  simp [branchLink, State.writeReg64, State.setPC, State.readReg64, RegFile.read,
    RegFile.write, pc, call, addr]

end Quic.RecvPN.ARM64
