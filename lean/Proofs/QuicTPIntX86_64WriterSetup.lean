import Expected.QuicTPIntX86_64WriterSetup
import Proofs.QuicTPIntX86_64Prefix
import Expected.QuicTPIntX86_64StageAddresses

namespace Quic.TPInt.X86_64

open X86

set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

private theorem advance (base : Val) (i n : Nat) :
    address base i + BitVec.ofNat 64 n = address base (i+n) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

private theorem store (s : Cpu) (disp : Val) (src : Operand) (value : Val) (n : Nat)
    (live : s.ms = none) (valid : src.isMem = false) (lock : src.locked = false)
    (read : s.readOperand .q (s.rip + BitVec.ofNat 64 n) src = value) :
    step ⟨.mov .q (.mem {base := some .rsp, disp}) src, n⟩ s =
      {s with mem := s.mem.writeSize .q (s.regs.rsp+disp) value, rip := s.rip + BitVec.ofNat 64 n} := by
  cases src <;> simp_all [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem,
    read, Cpu.writeOperand, Cpu.writeMem, Ea.addr, Ea.offset, Regs.get, Cpu.setRip]

private theorem lea (s : Cpu) (g : GPR) (disp : Val) (live : s.ms = none) :
    step ⟨.lea .q g {base := some .rsp, disp}, 5⟩ s =
      (s.setReg .q g (s.regs.rsp+disp)).setRip (s.rip+5) := by
  simp [step, Cpu.stopped, live, Ea.offset, Regs.get]

private def relative (stage : Fin 3) : Val :=
  if stage.val = 0 then -16582 else if stage.val = 1 then -16658 else -16732

private theorem stageValues (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have bound := i.isLt
  rcases i with ⟨x,hx⟩
  simp only [Fin.ext_iff] at *
  omega

private theorem stageCases {p : Fin 3 → Prop} (h₀ : p 0) (h₁ : p 1) (h₂ : p 2) (i : Fin 3) : p i := by
  rcases stageValues i with rfl | rfl | rfl
  · exact h₀
  · exact h₁
  · exact h₂

private theorem writer_setup_runs :
  ∀ (base : Val) (stage : Fin 3) (s : Cpu),
    s.rip = address base (writerSetupOffset stage) →
    s.ms = none →
    memoryImage base s.mem = bytes →
    apart base 318 (s.regs.rsp - 8) 112 →
    canonical (writerBase base) = true →
    ∃ t, Fetched base s (writerSetupPCs base stage) t ∧
      AddressFetched base s (writerSetupEvents base stage s.regs.rsp) t ∧
      t = { s with
        regs := {s.regs with rdi := s.regs.rsp + 64, rsi := s.regs.rsp + 72, rdx := s.regs.rsp + 80, rsp := s.regs.rsp - 8}
        rip := writerBase base
        mem := writerSetupMem s.mem s.regs.rsp s.regs.rsi s.regs.rdi
          (address base (writerSetupOffset stage + 39)) } := by
  intro base stage s pc live image apartCode target
  let off := writerSetupOffset stage
  let sp := s.regs.rsp
  let words : List (Val × Val) := [(sp+64,s.regs.rsi), (sp+72,8), (sp+96,s.regs.rdi)]
  let m1 := writeWords s.mem (words.take 1)
  let m2 := writeWords s.mem (words.take 2)
  let m3 := writeWords s.mem words
  let a := {s with mem := m1, rip := address base (off+5)}
  let b := {a with mem := m2, rip := address base (off+14)}
  let c := {b with mem := m3, rip := address base (off+19)}
  let d := {c with regs := {c.regs with rdi := sp+64}, rip := address base (off+24)}
  let e := {d with regs := {d.regs with rsi := sp+72}, rip := address base (off+29)}
  let f := {e with regs := {e.regs with rdx := sp+80}, rip := address base (off+34)}
  let t := { f with
    regs := {f.regs with rsp := sp - 8}
    rip := writerBase base
    mem := writerSetupMem s.mem sp s.regs.rsi s.regs.rdi (address base (off+39)) }
  have cached (xs : List (Val × Val)) (smaller : ∀ p ∈ xs, p ∈ words) :
      memoryImage base (writeWords s.mem xs) = bytes := by
    rw [← image]
    unfold memoryImage
    apply List.map_congr_left
    intro i hi
    apply congrArg UInt8.ofBitVec
    apply foldOutside
    intro p hp j hj
    have atSlot (k : Nat) (h : k+8 ≤ 112) (slot : p.1 = address (sp - 8) k) :
        address base i ≠ address p.1 j := by
      rw [slot]
      have sum : address (address (sp - 8) k) j = address (sp - 8) (k+j) := by
        unfold address
        simp [BitVec.ofNat_add, BitVec.add_assoc]
      rw [sum]
      exact apartCode i (List.mem_range.mp hi) (k+j) (by omega)
    have inWords := smaller p hp
    simp only [words, List.mem_cons, List.not_mem_nil, or_false] at inWords
    rcases inWords with h | h | h
    · exact atSlot 72 (by decide) (by rw [h]; unfold address; bv_omega)
    · exact atSlot 80 (by decide) (by rw [h]; unfold address; bv_omega)
    · exact atSlot 104 (by decide) (by rw [h]; unfold address; bv_omega)
  have m1Image := cached (words.take 1) (fun _ h => List.mem_of_mem_take h)
  have m2Image := cached (words.take 2) (fun _ h => List.mem_of_mem_take h)
  have m3Image := cached words (fun _ h => h)
  have delta : address base (off+39) + relative stage = writerBase base := by
    exact stageCases (p := fun i => address base (writerSetupOffset i+39) + relative i = writerBase base)
      (by change base+86+(-16582 : Val) = base-0x4070; bv_omega)
      (by change base+162+(-16658 : Val) = base-0x4070; bv_omega)
      (by change base+236+(-16732 : Val) = base-0x4070; bv_omega) stage
  have ex0 : step ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rsi), 5⟩ s = a := by
    rw [store s 64 (.reg .rsi) s.regs.rsi 5 live rfl rfl
      (by exact BitVec.and_allOnes), pc]
    change {s with mem := m1, rip := address base off + BitVec.ofNat 64 5} = a
    rw [advance]
  have ex1 : step ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.imm 8), 9⟩ a = b := by
    rw [store a 72 (.imm 8) 8 9 live rfl rfl (by rfl)]
    change {a with mem := m2, rip := address base (off+5) + BitVec.ofNat 64 9} = b
    rw [advance]
  have ex2 : step ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .rdi), 5⟩ b = c := by
    rw [store b 96 (.reg .rdi) s.regs.rdi 5 live rfl rfl (by exact BitVec.and_allOnes)]
    change {b with mem := m3, rip := address base (off+14) + BitVec.ofNat 64 5} = c
    rw [advance]
  have ex3 : step ⟨.lea .q .rdi {base := some .rsp, disp := 64}, 5⟩ c = d := by
    rw [lea c .rdi 64 live]
    change {c with regs := {c.regs with rdi := sp+64}, rip := address base (off+19) + BitVec.ofNat 64 5} = d
    rw [advance]
  have ex4 : step ⟨.lea .q .rsi {base := some .rsp, disp := 72}, 5⟩ d = e := by
    rw [lea d .rsi 72 live]
    change {d with regs := {d.regs with rsi := sp+72}, rip := address base (off+24) + BitVec.ofNat 64 5} = e
    rw [advance]
  have ex5 : step ⟨.lea .q .rdx {base := some .rsp, disp := 80}, 5⟩ e = f := by
    rw [lea e .rdx 80 live]
    change {e with regs := {e.regs with rdx := sp+80}, rip := address base (off+29) + BitVec.ofNat 64 5} = f
    rw [advance]
  have ex6 : step ⟨.call (.rel (relative stage)), 5⟩ f = t := by
    have resume : f.rip + 5 = address base (off+39) := advance base (off+34) 5
    have jump : f.rip + 5 + relative stage = writerBase base := by rw [resume, delta]
    have fLive : f.ms = none := live
    change (if f.stopped then f else
      if canonical (f.rip + 5 + relative stage) then _ else _) = _
    simp only [Cpu.stopped, fLive, Option.isSome_none, Bool.false_eq_true, if_false]
    have jump' : f.rip + 5#64 + relative stage = writerBase base := jump
    have resume' : f.rip + 5#64 = address base (off+39) := resume
    change (if canonical (f.rip + 5#64 + relative stage) = true then _ else _) = _
    rw [jump', target, if_pos rfl, resume']
    rfl
  have next (x y : Cpu) (i : Instr) (n : Nat) {trace : List Val} {events : List Observation}
      (bounded : n ≤ 34) (on : x.ms = none) (site : x.rip = address base (off+n)) (body : memoryImage base x.mem = bytes)
      (decoded : ∀ k : Fin 3, decode (bytes.drop (writerSetupOffset k+n)) = some (.instruction
        (if n = 34 then ⟨.call (.rel (relative k)), 5⟩ else i)))
      (effect : step (if n = 34 then ⟨.call (.rel (relative stage)), 5⟩ else i) x = y)
      (tail : Fetched base y trace t ×' AddressFetched base y events t) :
      Fetched base x (address base (off+n) :: trace) t ×'
        AddressFetched base x (observeWrapper x (if n = 34 then ⟨.call (.rel (relative stage)), 5⟩ else i) ++ events) t := by
    have found : fetch base x = some (.instruction (if n = 34 then ⟨.call (.rel (relative stage)), 5⟩ else i)) := by
      unfold fetch
      have diff : address base (off+n) - base = BitVec.ofNat 64 (off+n) := by unfold address; bv_omega
      have small : off+n < 2^64 := by
        unfold off writerSetupOffset
        have := stage.isLt
        split <;> omega
      rw [body, site, diff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
      exact decoded stage
    exact ⟨site ▸ .next on found (effect.symm ▸ tail.1),.next on found (effect.symm ▸ tail.2)⟩
  have walk :=
    next s a ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rsi), 5⟩ 0 (by decide) live pc image (by intro j; rcases stageValues j with rfl | rfl | rfl <;> decide +kernel) ex0 <|
    next a b ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.imm 8), 9⟩ 5 (by decide) live rfl m1Image (by intro j; rcases stageValues j with rfl | rfl | rfl <;> decide +kernel) ex1 <|
    next b c ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .rdi), 5⟩ 14 (by decide) live rfl m2Image (by intro j; rcases stageValues j with rfl | rfl | rfl <;> decide +kernel) ex2 <|
    next c d ⟨.lea .q .rdi {base := some .rsp, disp := 64}, 5⟩ 19 (by decide) live rfl m3Image (by intro j; rcases stageValues j with rfl | rfl | rfl <;> decide +kernel) ex3 <|
    next d e ⟨.lea .q .rsi {base := some .rsp, disp := 72}, 5⟩ 24 (by decide) live rfl m3Image (by intro j; rcases stageValues j with rfl | rfl | rfl <;> decide +kernel) ex4 <|
    next e f ⟨.lea .q .rdx {base := some .rsp, disp := 80}, 5⟩ 29 (by decide) live rfl m3Image (by intro j; rcases stageValues j with rfl | rfl | rfl <;> decide +kernel) ex5 <|
    next f t ⟨.call (.rel (relative stage)), 5⟩ 34 (by decide) live rfl m3Image
      (by intro j; rcases stageValues j with rfl | rfl | rfl <;> simp only [if_true] <;> decide +kernel) ex6 ⟨.done t,.done t⟩
  refine ⟨t,walk.1,?_,rfl⟩
  simpa [pc,writerSetupEvents,observeWrapper,Ea.addr,Ea.offset,Regs.get,a,b,c,d,e,f,sp,off] using walk.2

theorem writer_setup_equal : WriterSetupExpected := by
  intro base stage s pc live image h1 h2
  obtain ⟨t,fetched,_,facts⟩ := writer_setup_runs base stage s pc live image h1 h2
  exact ⟨t,fetched,facts⟩

theorem writer_setup_trace_equal : WriterSetupTraceExpected := by
  intro base stage s pc live image h1 h2
  obtain ⟨t,fetched,observed,_⟩ := writer_setup_runs base stage s pc live image h1 h2
  exact ⟨t,fetched,observed⟩

end Quic.TPInt.X86_64
