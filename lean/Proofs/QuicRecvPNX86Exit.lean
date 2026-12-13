import Proofs.QuicRecvPNX86Publish

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr retPC)

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

def restoreStack (s : Cpu) : Cpu :=
  {s with
    regs := {s.regs with rsp := s.regs.rsp + 40}
    flags := Flags.add .q s.regs.rsp 40 s.flags
    rip := addr s.rip 4}

theorem addFrameSize (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ s = restoreStack s := by
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Value.trunc, Size.mask, mask, Value.writeView, Regs.set, Regs.get, addr, Flags.addResult, restoreStack]

def popSaved (s : Cpu) (r : GPR) (n : Nat) : Cpu :=
  {s with regs := ({s.regs with rsp := s.regs.rsp + 8}).set r (s.mem.readSize .q s.regs.rsp), rip := addr s.rip n}

def popOffset : Nat → Nat
  | 0 => 261 | 1 => 263 | 2 => 265 | 3 => 267 | 4 => 269 | 5 => 270 | _ => 271

def popWidth (k : Nat) : Nat := if k < 4 then 2 else 1

def popThrough (s : Cpu) : Nat → Cpu
  | 0 => restoreStack s
  | k+1 => popSaved (popThrough s k) (savedReg (5-k)) (popWidth k)

structure Popping {os : OS} (l : Load os.profile) (g : Guest) (s q : Cpu) (k : Nat) : Prop where
  pc : q.rip = addr l.actualEntry (popOffset k)
  live : q.ms = none
  memory : q.mem = s.mem
  stack : q.regs.rsp = spill g.machine (6-k)
  status : q.regs.rax = s.regs.rax
  registers : ∀ j < 6, q.regs.get (savedReg j) =
    if 6-k ≤ j then g.machine.regs.get (savedReg j) else s.regs.get (savedReg j)

private theorem popWidthForm (k : Fin 6) :
    receiverEncodings[72+k.val]!.1 = popOffset k.val ∧
    receiverEncodings[72+k.val]!.2.2 = ⟨.pop .q (.reg (savedReg (5-k.val))), popWidth k.val⟩ ∧
    popOffset k.val + popWidth k.val = popOffset (k.val+1) := by decide +kernel +revert

theorem stackAtPop {os : OS} {l : Load os.profile} {g : Guest} {s : Cpu} (ready : ExitReady l g s) :
    (restoreStack s).regs.rsp = spill g.machine 6 := by
  change s.regs.rsp + 40#64 = _
  rw [ready.stack, bodyStack, spillLocation _ (by decide)]
  exact address_add _ _ _

def popEvents (base : Address) (s : Cpu) : Nat → List Access
  | 0 => [instruction base 257 4]
  | n+1 => popEvents base s n ++ [readWordEvent base (popOffset n) (popWidth n) (spill s (6-n))]

theorem popOne {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s q : Cpu} (ready : ExitReady l g s) {k : Nat} (n : k < 6) (h : Popping l g s q k) :
    let t := popSaved q (savedReg (5-k)) (popWidth k)
    ∃ es, Fragment l q es [] t ∧ es.length = 1 ∧ Popping l g s t (k+1) ∧ es =
      [readWordEvent l.actualEntry (popOffset k) (popWidth k) (spill g.machine (6-k))] := by
  let t := popSaved q (savedReg (5-k)) (popWidth k)
  let i : Fin receiverEncodings.length := ⟨72+k, by have lim : receiverEncodings.length = 79 := rfl; omega⟩
  have lookup : receiverEncodings[i] = receiverEncodings[72+k]! := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show 72+k < receiverEncodings.length from i.isLt)]
    rfl
  obtain ⟨off, inst, next⟩ := popWidthForm ⟨k,n⟩
  have eq : row i = ⟨.pop .q (.reg (savedReg (5-k))), popWidth k⟩ := by
    unfold row
    rw [lookup, inst]
  have pc : q.rip = addr l.actualEntry receiverEncodings[i].1 := by rw [lookup, off]; exact h.pc
  have ran := one loaded i (h.memory.symm ▸ ready.image) h.live pc (show step (row i) q = t by
    rw [eq]; exact popReg _ _ _ h.live)
  have calls : callsAt l (row i) q t = [] := by rw [eq]; rfl
  rw [calls] at ran
  have loadWord : q.mem.readSize .q q.regs.rsp = g.machine.regs.get (savedReg (5-k)) := by
    rw [h.memory, h.stack, show 6-k = 5-k+1 by omega]
    exact ready.saved.2 _ (by omega)
  refine ⟨_, ran, rfl, ⟨offsetPC h.pc next, h.live, h.memory, ?_, ?_, ?_⟩, ?_⟩
  · have diff : 6-k = (6-(k+1))+1 := by omega
    have noRsp : savedReg (5-k) ≠ .rsp := by
      unfold savedReg
      split <;> decide
    change (({q.regs with rsp := q.regs.rsp + 8#64}).set (savedReg (5-k)) _).rsp = _
    have rt : ∀ (r : GPR) (rs : Regs) (v : Word), r ≠ .rsp → (rs.set r v).rsp = rs.rsp := by
      intro r rs v hr
      cases r <;> first | rfl | contradiction
    rw [rt _ _ _ noRsp, h.stack, spillLocation _ (by omega), spillLocation _ (by omega)]
    change addr (addr (frame g.machine) (96 - 8*(6-k))) 8 = _
    rw [address_add, show 96 - 8*(6-k) + 8 = 96 - 8*(6-(k+1)) by omega]
  · have noRax : savedReg (5-k) ≠ .rax := by
      unfold savedReg
      split <;> decide
    exact (show t.regs.get .rax = q.regs.get .rax by
      unfold t popSaved
      cases hs : savedReg (5-k) <;> simp_all [Regs.get, Regs.set]).trans h.status
  · intro j hj
    have nk : 5-k ≤ 5 := by omega
    have finite (j : Nat) (h : j < 6) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    have known := h.registers j hj
    have old : 6 - (k+1) = 5-k := by omega
    rw [old]
    change (({q.regs with rsp := q.regs.rsp + 8}).set (savedReg (5-k))
      (q.mem.readSize .q q.regs.rsp)).get (savedReg j) = _
    rw [loadWord]
    by_cases sign : 5-k ≤ j
    · rw [if_pos sign]
      by_cases idx : 5-k = j
      · rw [idx]
        rcases finite j hj with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · rw [if_pos (by omega)] at known
        have neReg (a b : Nat) (ha : a < 6) (hb : b < 6) (neq : a ≠ b) : savedReg a ≠ savedReg b := by
          rcases finite a ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
            rcases finite b hb with rfl | rfl | rfl | rfl | rfl | rfl <;> first | contradiction | decide
        have keep : ∀ (a b : GPR) (rs : Regs) (v : Word), a ≠ b → (rs.set a v).get b = rs.get b := by
          intro a b rs v ne
          cases a <;> cases b <;> first | contradiction | rfl
        rw [keep _ _ _ _ (neReg _ _ (by omega) hj idx)]
        rcases finite j hj with rfl | rfl | rfl | rfl | rfl | rfl <;> exact known
    · rw [if_neg sign, if_neg (by omega)] at *
      rcases finite (5-k) (by omega) with h0 | h0 | h0 | h0 | h0 | h0 <;>
        rcases finite j hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | (exfalso; omega) | (rw [h0]; exact known)
  · rw [eq]
    change [(⟨q.rip, q.rip, popWidth k, some (q.regs.rsp,8), none⟩ : Access)] = _
    rw [h.pc, h.stack]
    rfl

theorem restoreAll {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} (ready : ExitReady l g s) (n : Nat) (within : n ≤ 6) :
    ∃ es, Fragment l s es [] (popThrough s n) ∧ es.length = n+1 ∧ Popping l g s (popThrough s n) n ∧ es = popEvents l.actualEntry g.machine n := by
  induction n with
  | zero =>
    have f : Fragment l s [observe (row ⟨71, by decide⟩) s] [] (restoreStack s) :=
      one loaded ⟨71, by decide⟩ ready.image ready.live ready.pc (addFrameSize _ ready.live)
    refine ⟨_, f, rfl, ⟨offsetPC ready.pc rfl, ready.live, rfl, stackAtPop ready, rfl, ?_⟩, ?_⟩
    · intro j hj
      rw [if_neg (by omega)]
      have finite : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases finite with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · simp only [popEvents]
      observe_word
      rw [ready.pc]
  | succ n ih =>
    obtain ⟨es, first, size, popping, prevTrace⟩ := ih (by omega)
    obtain ⟨fs, last, inc, done, nextTrace⟩ := popOne loaded ready (by omega) popping
    exact ⟨es++fs, first.append last, by simp [size, inc, Nat.add_assoc], done, by rw [prevTrace, nextTrace]; rfl⟩

def returning (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+8}, rip := s.mem.readSize .q s.regs.rsp}

theorem retWord (s : Cpu) (live : s.ms = none) (canon : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step ⟨.ret, 1⟩ s = returning s := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.readMem,
    Cpu.setReg, Regs.get, Regs.set, returning, canon]

theorem finalizePops {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s q : Cpu} (ready : ExitReady l g s) (restored : Popping l g s q 6) :
    ∃ es t, Fragment l q es [] t ∧ es.length = 1 ∧ t.rip = retPC l ∧ t.ms = none ∧
      t.regs.rsp = g.machine.regs.rsp + 8 ∧
      (∀ r ∈ [GPR.rbx, .rbp, .r12, .r13, .r14, .r15], t.regs.get r = g.machine.regs.get r) ∧
      t.regs.rax = s.regs.rax ∧ t.mem = s.mem ∧
      es = [readWordEvent l.actualEntry 271 1 g.machine.regs.rsp] := by
  let t := returning q
  have sp : q.regs.rsp = g.machine.regs.rsp := by
    have h := restored.stack
    simpa only [Nat.sub_self, spill, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.sub_zero] using h
  have link : q.mem.readSize .q q.regs.rsp = retPC l := by rw [restored.memory, sp, ready.link]
  have img : HasImage q.mem l.actualEntry Linked.recvX86.bytes := restored.memory.symm ▸ ready.image
  have canon : canonical (q.mem.readSize .q q.regs.rsp) = true := link.symm ▸ loaded.canonicalReturn
  have last : Fragment l q [observe (row ⟨78, by decide⟩) q] [] t :=
    one loaded (q := q) (t := t) ⟨78, by decide⟩ img restored.live restored.pc (retWord q restored.live canon)
  refine ⟨_, t, last, rfl, link, restored.live,
    congrArg (· + (8 : Word)) sp, ?_, restored.status, restored.memory, ?_⟩
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact restored.registers 0 (by decide)
    · exact restored.registers 1 (by decide)
    · exact restored.registers 2 (by decide)
    · exact restored.registers 3 (by decide)
    · exact restored.registers 4 (by decide)
    · exact restored.registers 5 (by decide)
  · have endPC : q.rip = addr l.actualEntry 271 := restored.pc
    observe_word
    rw [endPC, sp]

def exitEvents (base : Address) (s : Cpu) : List Access :=
  popEvents base s 6 ++ [readWordEvent base 271 1 s.regs.rsp]

theorem finishExit {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} (ready : ExitReady l g s) :
    ∃ es t, Fragment l s es [] t ∧ es.length = 8 ∧ t.rip = retPC l ∧ t.ms = none ∧
      t.regs.rsp = g.machine.regs.rsp + 8 ∧
      (∀ r ∈ [GPR.rbx, .rbp, .r12, .r13, .r14, .r15], t.regs.get r = g.machine.regs.get r) ∧
      t.regs.rax = s.regs.rax ∧ t.mem = s.mem ∧ es = exitEvents l.actualEntry g.machine := by
  obtain ⟨es, first, len, restored, popsTrace⟩ := restoreAll loaded ready 6 (by decide)
  obtain ⟨fs, t, last, size, pc, live, sp, saved, status, mem, returnTrace⟩ := finalizePops loaded ready restored
  exact ⟨es++fs, t, first.append last, by simp [len, size], pc, live, sp, saved, status, mem, by rw [popsTrace, returnTrace]; rfl⟩

end Quic.RecvPN.X86_64
