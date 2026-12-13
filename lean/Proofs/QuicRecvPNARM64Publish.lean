import Proofs.QuicRecvPNARM64Memory
import Proofs.QuicRecvPNARM64Body

namespace Quic.RecvPN.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxRecDepth 20000

def stored (s : State) (address value : Word) :=
  (s.setMem (s.mem.write64 address value)).advancePC

def storedWord (pc destination : Address) : Access :=
  ⟨pc, pc, 4, none, some (destination, 8)⟩

theorem writeSeenKeepsReady {os : OS} {l : Load os.profile} {b : Layout} {sp : Address}
    (g : Geometry l b sp) {s : State} (ready : Ready l s) (value : Word) :
    Ready l (stored s b.seen.base value) := by
  let recv : Region := ⟨l.actualEntry, (Linked.recvCode os.profile).bytes.length⟩
  have member : recv ∈ codeRegions l := by simp [recv, codeRegions]
  have rest := (List.pairwise_cons.mp g.separate).2
  have rest := (List.pairwise_cons.mp rest).2
  have separate := (List.pairwise_cons.mp rest).1 recv (by simp [member])
  refine ⟨?_, ready.2.1, ready.2.2⟩
  apply write64KeepsImage ready.1 value
  intro i hi j hj eq
  apply separate (addr b.seen.base j)
    (regionAt (g.valid _ (by simp)) (by have h := g.extent.2.2; omega))
  exact eq ▸ regionAt (codeValid g recv member) hi

theorem normalStatus {os : OS} {l : Load os.profile} {s : State}
    (ready : Ready l s) (pc : s.pc = addr l.actualEntry 240) :
    ∃ t, Fragment l s [plain l.actualEntry 240, plain l.actualEntry 244] [] t ∧
      t.pc = addr l.actualEntry 252 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      t.status = s.status ∧ w t 0 = 0 := by
  let q := moved s 0 0
  let t := q.setPC (addr l.actualEntry 252)
  have movedPC : q.pc = addr l.actualEntry 244 := advanceAt pc
  have readyQ : Ready l q := readyTransport ready rfl rfl
  have step0 := moveConstantExec ⟨60, by decide⟩ ready pc 0 0 (by decide +kernel)
  have step1 := jump ⟨61, by decide⟩ readyQ movedPC 8 (by decide +kernel)
  have target : q.pc + (8 : Word) = addr l.actualEntry 252 := by
    rw [movedPC]
    simp [addr, BitVec.add_assoc]
  rw [target] at step1
  exact ⟨t, step0.append step1, rfl, rfl, rfl, rfl, movedSelf _ _ (by decide) _⟩

theorem failStatus {os : OS} {l : Load os.profile} {s : State}
    (ready : Ready l s) (pc : s.pc = addr l.actualEntry 248) :
    ∃ t, Fragment l s [plain l.actualEntry 248] [] t ∧
      t.pc = addr l.actualEntry 252 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      t.status = s.status ∧ w t 0 = 2 := by
  exact ⟨moved s 0 2, moveConstantExec ⟨62, by decide⟩ ready pc 0 2 (by decide +kernel),
    advanceAt pc, rfl, rfl, rfl, movedSelf _ _ (by decide) _⟩

theorem publishFresh {os : OS} {l : Load os.profile} {b : Layout} {sp : Address}
    (g : Geometry l b sp) {s : State} (ready : Ready l s) (pc : s.pc = addr l.actualEntry 224)
    (out : w s 26 = b.seen.base) (write : s.mem.canWrite b.seen.base 8 = true) :
    ∃ t, Fragment l s [storedWord (addr l.actualEntry 224) b.seen.base,
        plain l.actualEntry 228, plain l.actualEntry 240, plain l.actualEntry 244] [] t ∧
      t.pc = addr l.actualEntry 252 ∧ t.mem = s.mem.write64 b.seen.base 0 ∧ t.sp = s.sp ∧
      t.status = s.status ∧ w t 0 = 0 := by
  let q := stored s b.seen.base 0
  let j := q.setPC (addr l.actualEntry 240)
  have base : s.readReg64 (.gpr 26) + (0 : Word) = b.seen.base := by
    change w s 26 + 0#64 = _
    rw [BitVec.add_zero, out]
  have step0 := storeWordExec ⟨56, by decide⟩ ready pc .xzr (.gpr 26) 0 (by decide +kernel)
    (by rfl) (base.symm ▸ write)
  rw [base] at step0
  have readyQ : Ready l q := writeSeenKeepsReady g ready 0
  have pcQ : q.pc = addr l.actualEntry 228 := advanceAt pc
  have step1 := jump ⟨57, by decide⟩ readyQ pcQ 12 (by decide +kernel)
  have target : q.pc + (12 : Word) = addr l.actualEntry 240 := by
    rw [pcQ]
    simp [addr, BitVec.add_assoc]
  rw [target] at step1
  have readyJ : Ready l j := readyTransport readyQ rfl rfl
  obtain ⟨t, steps, atEnd, mem, stack, status, r0⟩ := normalStatus readyJ rfl
  refine ⟨t, ?_, atEnd, mem, stack, status, r0⟩
  simpa only [storedWord, pc] using (step0.append step1).append steps

theorem publishDuplicate {os : OS} {l : Load os.profile} {b : Layout} {sp : Address}
    (g : Geometry l b sp) {s : State} (ready : Ready l s) (pc : s.pc = addr l.actualEntry 232)
    (out : w s 26 = b.seen.base) (write : s.mem.canWrite b.seen.base 8 = true) :
    ∃ t, Fragment l s [plain l.actualEntry 232, storedWord (addr l.actualEntry 236) b.seen.base,
        plain l.actualEntry 240, plain l.actualEntry 244] [] t ∧
      t.pc = addr l.actualEntry 252 ∧ t.mem = s.mem.write64 b.seen.base 1 ∧ t.sp = s.sp ∧
      t.status = s.status ∧ w t 0 = 0 := by
  let q := moved s 9 1
  let k := stored q b.seen.base 1
  have step0 : Fragment l s [plain l.actualEntry 232] [] q :=
    moveConstantExec ⟨58, by decide⟩ ready pc 9 1 (by decide +kernel)
  have readyQ : Ready l q := readyTransport ready rfl rfl
  have pcQ : q.pc = addr l.actualEntry 236 := advanceAt pc
  have base : q.readReg64 (.gpr 26) + (0 : Word) = b.seen.base := by
    change w q 26 + 0#64 = _
    rw [BitVec.add_zero, movedOther _ _ _ (by decide) _, out]
  have step1 := storeWordExec ⟨59, by decide⟩ readyQ pcQ (.gpr 9) (.gpr 26) 0 (by decide +kernel)
    (by rfl) (base.symm ▸ write)
  have value : q.readReg64 (.gpr 9) = 1 := movedSelf _ _ (by decide) _
  rw [base, value] at step1
  have readyK : Ready l k := writeSeenKeepsReady g readyQ 1
  have pcK : k.pc = addr l.actualEntry 240 := advanceAt pcQ
  obtain ⟨t, steps, atEnd, mem, stack, status, r0⟩ := normalStatus readyK pcK
  refine ⟨t, ?_, atEnd, mem, stack, status, r0⟩
  simpa only [storedWord, pcQ] using (step0.append step1).append steps

end Quic.RecvPN.ARM64
