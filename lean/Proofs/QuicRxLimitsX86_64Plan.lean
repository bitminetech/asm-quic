import Proofs.QuicRxLimitsX86_64Memory
import Proofs.QuicRxLimitsX86_64Flags

set_option maxRecDepth 5000
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false

namespace Quic.RxLimits.X86_64

open X86 Baseline
open Quic.Put24.Contract (Load Profile)

def site (base : Address) (i : Nat) : Address := address base offsets[i]!

def fetchWidth (i : Nat) : Nat := (encodings[i]?.map (·.2.len)).getD 0

def expectedObservation (p : Public) (i : Nat) : Access :=
  let reader := fun a => ⟨site p.entry i, fetchWidth i, some (a, 8), none⟩
  let writer := fun a => ⟨site p.entry i, fetchWidth i, none, some (a, 8)⟩
  match i with
  | 0 => reader p.buffers.request
  | 4 => reader (address p.buffers.request 8)
  | 5 => reader (address p.buffers.stream 328)
  | 8 => reader (address p.buffers.stream 320)
  | 17 => reader (address p.buffers.stream 336)
  | 23 => reader (address p.buffers.connection 2136)
  | 25 => reader (address p.buffers.connection 2128)
  | 27 => writer (address p.buffers.stream 320)
  | 28 => writer (address p.buffers.connection 2136)
  | 32 => writer (address p.buffers.stream 328)
  | 37 => writer p.buffers.output
  | 39 => reader p.stack
  | _ => ⟨site p.entry i, fetchWidth i, none, none⟩

def Plan (p : Public) : List Nat → Cpu → Cpu → Prop
  | [], s, t => s = t
  | i :: is, s, t =>
    s.rip = site p.entry i ∧
    s.mem.readSize .q s.regs.rsp = p.returnPC ∧
    (encodings[i]?.map fun row => observe row.2 s) = some (expectedObservation p i) ∧
    Plan p is (scalar p.entry s i) t

def along (p : Public) (s : Cpu) (rows : List Nat) : Cpu :=
  rows.foldl (scalar p.entry) s

theorem preservation_trans {s t u : Cpu} (st : preserved s t) (tu : preserved t u) : preserved s u := by
  refine ⟨fun r a b c d e f => (tu.1 r a b c d e f).trans (st.1 r a b c d e f),
    tu.2.1.trans st.2.1, tu.2.2.1.trans st.2.2.1, ?_⟩
  have h := congrArg (fun t : Cpu =>
      {t with regs := s.regs, rip := s.rip, flags := s.flags, mem := s.mem, oracle := s.oracle}) tu.2.2.2
  exact h.trans st.2.2.2

def written (s : Cpu) (i : Nat) : Word :=
  if i = 27 ∨ i = 32 then s.regs.r8 else s.regs.rax

theorem scalar_mem (p : Public) (s : Cpu) (i : Fin encodings.length)
    (obs : observe (inst i) s = expectedObservation p i.val) :
    (scalar p.entry s i.val).mem =
      match (expectedObservation p i.val).write with
      | none => s.mem
      | some (a, _) => s.mem.writeSize .q a (written s i.val) := by
  obtain ⟨i, hi⟩ := i
  change i < 40 at hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · have hs := congrArg Access.write obs
    change (observe ⟨.mov .q (.mem { base := some .rdi, disp := 320 }) (.reg .r8), 7⟩ s).write =
      some (address p.buffers.stream 320, 8) at hs
    simp only [observe, Ea.addr, Ea.offset, Scale.toVal, Regs.get, address,
      Option.some.injEq, Prod.mk.injEq, and_true, Bool.false_eq_true, if_false, BitVec.add_zero] at hs
    change s.regs.rdi + 0#64 + 320#64 = _ at hs
    simp only [BitVec.add_zero] at hs
    change s.mem.writeSize .q (address s.regs.rdi 320) s.regs.r8 =
      s.mem.writeSize .q (address p.buffers.stream 320) s.regs.r8
    simp only [address, BitVec.add_zero]
    rw [hs]
  · have hs := congrArg Access.write obs
    change (observe ⟨.mov .q (.mem { base := some .rsi, disp := 2136 }) (.reg .rax), 7⟩ s).write =
      some (address p.buffers.connection 2136, 8) at hs
    simp only [observe, Ea.addr, Ea.offset, Scale.toVal, Regs.get, address,
      Option.some.injEq, Prod.mk.injEq, and_true, Bool.false_eq_true, if_false, BitVec.add_zero] at hs
    change s.regs.rsi + 0#64 + 2136#64 = _ at hs
    simp only [BitVec.add_zero] at hs
    change s.mem.writeSize .q (address s.regs.rsi 2136) s.regs.rax =
      s.mem.writeSize .q (address p.buffers.connection 2136) s.regs.rax
    simp only [address, BitVec.add_zero]
    rw [hs]
  · rfl
  · rfl
  · rfl
  · have hs := congrArg Access.write obs
    change (observe ⟨.mov .q (.mem { base := some .rdi, disp := 328 }) (.reg .r8), 7⟩ s).write =
      some (address p.buffers.stream 328, 8) at hs
    simp only [observe, Ea.addr, Ea.offset, Scale.toVal, Regs.get, address,
      Option.some.injEq, Prod.mk.injEq, and_true, Bool.false_eq_true, if_false, BitVec.add_zero] at hs
    change s.regs.rdi + 0#64 + 328#64 = _ at hs
    simp only [BitVec.add_zero] at hs
    change s.mem.writeSize .q (address s.regs.rdi 328) s.regs.r8 =
      s.mem.writeSize .q (address p.buffers.stream 328) s.regs.r8
    simp only [address, BitVec.add_zero]
    rw [hs]
  · rfl
  · rfl
  · rfl
  · rfl
  · have hs := congrArg Access.write obs
    change (observe ⟨.mov .q (.mem { base := some .rcx }) (.reg .rax), 3⟩ s).write =
      some (p.buffers.output, 8) at hs
    simp only [observe, Ea.addr, Ea.offset, Scale.toVal, Regs.get, address,
      Option.some.injEq, Prod.mk.injEq, and_true, Bool.false_eq_true, if_false, BitVec.add_zero] at hs
    change s.regs.rcx + 0#64 + 0#64 = _ at hs
    simp only [BitVec.add_zero] at hs
    change s.mem.writeSize .q (address s.regs.rcx 0) s.regs.rax =
      s.mem.writeSize .q (p.buffers.output) s.regs.rax
    simp only [address, BitVec.add_zero]
    rw [hs]
  · rfl
  · rfl

theorem scalar_preserved (p : Public) (s : Cpu) (i : Fin encodings.length) :
    preserved s (scalar p.entry s i.val) := by
  obtain ⟨i, hi⟩ := i
  change i < 40 at hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [scalar, atPC, write, cmp, logic, Cpu.undefBit, branch, returned, store]
  all_goals
    refine ⟨?_, ?_, rfl, rfl⟩
    · intro r h0 h1 h2 h3 h4 h5
      cases r <;> first | rfl | contradiction
    · rfl

theorem run_unique {base stop : Address} {s t u : Cpu} {es fs : List Access}
    (a : Executes base stop es s t) (b : Executes base stop fs s u) :
    es = fs ∧ t = u := by
  induction a generalizing fs u with
  | done s ret =>
    cases b with
    | done => exact ⟨rfl, rfl⟩
    | next _ never _ _ => exact (never ret).elim
  | @next es s t inst live never fetch tail ih =>
    cases b with
    | done _ e => exact (never e).elim
    | @next fs s u j live' never' fetch' tail' =>
      have eq := Option.some.inj (fetch.symm.trans fetch')
      subst j
      obtain ⟨events, final⟩ := ih tail'
      exact ⟨congrArg (List.cons _) events, final⟩

end Quic.RxLimits.X86_64
