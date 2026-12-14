import Expected.QuicStreamHandleX86
import Proofs.QuicRd8X86_64

namespace Quic.StreamHandle.X86_64

open X86 Quic.Baseline
open Quic.Rd8.X86_64 (allOnes writeOutput_frame)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem wrapper_bytes (profile : Quic.Put24.Contract.Profile)
    (h : profile = .linuxX86 ∨ profile = .windowsX86 ∨ profile = .macosX86) :
    wrapperImage = Linked.image profile := by
  rcases h with rfl | rfl | rfl <;> decide +kernel

private def offsets : List Nat := [0,4,7,11,20,23,30,35,38,43,47]

private def op (i : Nat) : Instr := wrapperRows[i]!.2

private def partialMemory (base : Address) (s : Cpu) (i : Nat) : Mem :=
  ((setupStores s base).take (if i < 3 then 0 else if i < 4 then 1 else if i < 9 then 2 else 3)).foldl
    (fun m (address, value) => m.writeSize .q address value) s.mem

private def atStage (base : Address) (s : Cpu) (i : Nat) : Cpu :=
  if i = 0 then s else
    let u := (s.setReg .q .rsp (frame s)).setFlags (Flags.sub .q s.regs.rsp 24 s.flags)
    let u := if i ≥ 2 then
      (u.setReg .q .rsi (s.regs.rsi - s.regs.rdi)).setFlags
        (Flags.sub .q s.regs.rsi s.regs.rdi u.flags) else u
    let u := if i ≥ 5 then u.setReg .q .r8 s.regs.rdx else u
    let u := if i ≥ 6 then u.setReg .q .rsi (s.regs.rdi + 928) else u
    let u := if i ≥ 7 then u.setReg .q .rdx (frame s + 8) else u
    let u := if i ≥ 8 then u.setReg .q .rcx (frame s) else u
    let u := if i ≥ 9 then u.setReg .q .rsp (s.regs.rsp - 32) else u
    {u with
      mem := partialMemory base s i
      rip := if i = 9 then base - 240 else base + BitVec.ofNat 64 offsets[i]! }

private theorem eval (base : Address) (s : Cpu) (e : SetupEntry base s) (i : Fin 9) :
    step (op i) (atStage base s i) = atStage base s (i.val + 1) := by
  have inRange : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
      i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 := by omega
  rcases inRange with h | h | h | h | h | h | h | h | h <;> rw [h]
  all_goals
    simp (config := { decide := true }) [atStage, partialMemory, op, wrapperRows, offsets, setupStores,
      step, Cpu.stopped, e.running, e.pc, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, Size.bytes,
      Size.bits, allOnes, Flags.subResult, BitVec.add_assoc]
  · rfl
  · have dst : base + 18446744073709551376#64 = base - 240 := by bv_omega
    have stk : frame s - 8 = s.regs.rsp - 32 := by unfold frame; bv_omega
    have canon : canonical (base - 240#64) = true := e.targetCanonical
    have stk' : frame s - 8#64 = s.regs.rsp - 32#64 := stk
    simp [dst, stk', canon, Cpu.push, Cpu.setReg, Cpu.setRip, Cpu.writeMem, Regs.set,
      Regs.get, Value.writeView, Value.trunc, Size.mask, Size.bytes, Size.bits, allOnes, BitVec.add_assoc]

private theorem bodyStable (base : Address) (s : Cpu) (e : SetupEntry base s) (i : Nat) :
    code base (partialMemory base s i) = wrapperImage := by
  have word (p v : Address) (h : (p,v) ∈ setupStores s base) (k : Nat) (hk : k < 48) :
      ∀ j, j < 8 → base + BitVec.ofNat 64 k ≠ p + BitVec.ofNat 64 j := by
    intro j hj
    simp only [setupStores, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · rw [show frame s = s.regs.rsp - 32 + 8 by unfold frame; bv_omega]
      rw [BitVec.add_assoc]
      simpa [BitVec.ofNat_add] using e.stackCodeApart k hk (8+j) (by omega)
    · rw [show frame s + 8 = s.regs.rsp - 32 + 16 by unfold frame; bv_omega]
      rw [BitVec.add_assoc]
      simpa [BitVec.ofNat_add] using e.stackCodeApart k hk (16+j) (by omega)
    · exact e.stackCodeApart k hk j (by omega)
  have fold (ws : List (Address × Address)) (sub : ∀ w ∈ ws, w ∈ setupStores s base)
      (m : Mem) (img : code base m = wrapperImage) :
      code base (ws.foldl (fun m (address, value) => m.writeSize .q address value) m) =
        wrapperImage := by
    induction ws generalizing m with
    | nil => exact img
    | cons row tail ih =>
      apply ih (fun x h => sub x (List.mem_cons_of_mem _ h))
      rw [← img]
      unfold code
      apply List.map_congr_left
      intro k hk
      exact congrArg UInt8.ofBitVec (writeOutput_frame m row.1 _ row.2
        (word row.1 row.2 (sub row (by simp)) k (List.mem_range.mp hk)))
  exact fold _ (fun w h => List.mem_of_mem_take h) _ e.image

private theorem one {base : Address} {s u : Cpu} {trace : List Quic.Handle.Registered.TraceEvent}
    (e : SetupEntry base s) (i : Fin 9)
    (tail : Fetched base (atStage base s (i.val + 1)) trace u) :
    Fetched base (atStage base s i) (observe (atStage base s i) (op i) :: trace) u := by
  have region : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
      i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 := by omega
  have live : (atStage base s i).ms = none := by
    rcases region with h | h | h | h | h | h | h | h | h <;> rw [h] <;> exact e.running
  have memory : (atStage base s i).mem = partialMemory base s i := by
    rcases region with h | h | h | h | h | h | h | h | h <;> rw [h] <;> rfl
  have pct : (atStage base s i).rip = base + BitVec.ofNat 64 offsets[i.val]! := by
    rcases region with h | h | h | h | h | h | h | h | h <;> rw [h]
    · simpa [atStage, offsets] using e.pc
    all_goals rfl
  apply Fetched.next live
  · unfold fetch
    rw [memory, bodyStable base s e i, pct, BitVec.add_comm base, BitVec.add_sub_cancel]
    rcases region with h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide +kernel
  · rwa [eval base s e i]

theorem setup : SetupExpected := by
  intro base s e
  refine ⟨atStage base s 9, ?_, e.running, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · have t8 := one e 8 (.done (atStage base s 9))
    have t7 := one e 7 t8
    have t6 := one e 6 t7
    have t5 := one e 5 t6
    have t4 := one e 4 t5
    have t3 := one e 3 t4
    have t2 := one e 2 t3
    have t1 := one e 1 t2
    have t0 := one e 0 t1
    have val0 : ((0 : Fin 9) : Nat) = 0 := rfl
    have val1 : ((1 : Fin 9) : Nat) = 1 := rfl
    have val2 : ((2 : Fin 9) : Nat) = 2 := rfl
    have val3 : ((3 : Fin 9) : Nat) = 3 := rfl
    have val4 : ((4 : Fin 9) : Nat) = 4 := rfl
    have val5 : ((5 : Fin 9) : Nat) = 5 := rfl
    have val6 : ((6 : Fin 9) : Nat) = 6 := rfl
    have val7 : ((7 : Fin 9) : Nat) = 7 := rfl
    have val8 : ((8 : Fin 9) : Nat) = 8 := rfl
    have stack : frame s - 8#64 = s.regs.rsp - 32#64 := by unfold frame; bv_omega
    simpa (config := { decide := true }) [val0, val1, val2, val3, val4, val5, val6, val7, val8, atStage, e.pc, offsets, observe, op,
      wrapperRows, Quic.Handle.X86_64.observe, setupTrace, Ea.addr, Ea.offset, Regs.get, Regs.set,
      Cpu.setReg, Cpu.setFlags, Value.writeView, Value.trunc, Size.mask, Size.bits, allOnes,
      stack] using t0
  · rfl

theorem finish : FinishExpected := by
  intro base s e
  let after := {s with
    regs := {s.regs with rsp := s.regs.rsp + 24}
    flags := Flags.add .q s.regs.rsp 24 s.flags
    rip := base + 47}
  let t := {after with
    regs := {after.regs with rsp := s.regs.rsp + 32}
    rip := s.mem.readSize .q (s.regs.rsp + 24)}
  have add : step (op 9) s = after := by
    simp [op, wrapperRows, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
      Cpu.setRip, Flags.addResult, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask,
      Size.bytes, Size.bits, allOnes, e.pc, after, BitVec.add_assoc]
  have ret : step (op 10) after = t := by
    have h := Quic.Rd8.X86_64.ret after (show after.ms = none from e.running)
      (show canonical (after.mem.readSize .q after.regs.rsp) = true from e.returnCanonical)
    simpa [op, wrapperRows, Quic.Rd8.X86_64.returnInstruction, t, after, BitVec.add_assoc] using h
  have fetchAdd : fetch base s = some (op 9) := by
    unfold fetch
    rw [e.image, e.pc, BitVec.add_comm base, BitVec.add_sub_cancel]
    decide +kernel
  have fetchRet : fetch base after = some (op 10) := by
    unfold fetch
    have mem : after.mem = s.mem := rfl
    have pc : after.rip = base + 47 := rfl
    rw [mem, e.image, pc, BitVec.add_comm base, BitVec.add_sub_cancel]
    decide +kernel
  have step1 : Fetched base after [observe after (op 10)] t := by
    apply Fetched.next (show after.ms = none from e.running) fetchRet
    rw [ret]
    exact .done _
  have both : Fetched base s [observe s (op 9), observe after (op 10)] t := by
    apply Fetched.next e.running fetchAdd
    rwa [add]
  refine ⟨t, ?_, e.running, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simpa [observe, op, wrapperRows, Quic.Handle.X86_64.observe, finishTrace, e.pc, after] using both

end Quic.StreamHandle.X86_64
