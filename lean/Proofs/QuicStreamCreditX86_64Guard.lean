import Proofs.QuicStreamCreditX86_64Steps

namespace Quic.StreamCredit.X86_64
open X86 Baseline

set_option linter.unusedSimpArgs false

structure Ready (base stop : Address) (s : Cpu) : Prop where
  loaded : HasImage base s.mem
  live : s.ms = none
  apart : ∀ i ∈ offsets, address base i ≠ stop
  canonical : ∀ i ∈ offsets, X86.canonical (address base i) = true

inductive Walk (base stop : Address) : List Access → Cpu → Cpu → Prop where
  | nil (s) : Walk base stop [] s s
  | cons {s t u : Cpu} {e : Access} {events : List Access} {i : Instr}
      (live : s.ms = none) (ongoing : s.rip ≠ stop)
      (fetched : fetch base s = some i) (atEvent : observe i s = e)
      (retired : step i s = t) (tail : Walk base stop events t u) :
      Walk base stop (e :: events) s u

theorem Walk.append {b r : Address} {s t u : Cpu} {es fs : List Access}
    (first : Walk b r es s t) (second : Walk b r fs t u) : Walk b r (es ++ fs) s u := by
  induction first with
  | nil => exact second
  | cons l n f e p _ ih => exact .cons l n f e p (ih second)

theorem Walk.finish {b r : Address} {s t : Cpu} {es : List Access}
    (walk : Walk b r es s t) (returned : t.rip = r) : Executes b r es s t := by
  induction walk with
  | nil s => exact .done s returned
  | cons l n f e p _ ih =>
    subst e
    rw [← p] at ih
    exact .next l n f (ih returned)

private theorem zip_left {α β : Type} {l : List α} {r : List β} {a : α} {b : β}
    (member : (a,b) ∈ l.zip r) : a ∈ l := by
  induction l generalizing r with
  | nil => simp at member
  | cons x xs ih =>
    cases r with
    | nil => simp at member
    | cons y ys =>
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at member
      exact member.elim (fun h => List.mem_cons.mpr (.inl h.1))
        (fun h => List.mem_cons.mpr (.inr (ih h)))

theorem atStep {b r : Address} {s t : Cpu} {e : Access} {off : Nat} {op : Instr} {bs : List UInt8}
    (h : Ready b r s) (pc : s.rip = address b off) (site : (off, bs, op) ∈ sites)
    (event : observe op s = e) (retired : step op s = t) : Walk b r [e] s t := by
  have loc : off ∈ offsets := zip_left site
  exact .cons h.live (pc ▸ h.apart _ loc) (fetch_at _ _ _ _ _ pc h.loaded site)
    event retired (.nil _)

theorem Ready.same {b r : Address} {s t : Cpu} (h : Ready b r s)
    (mem : t.mem = s.mem) (live : t.ms = s.ms) : Ready b r t :=
  ⟨mem ▸ h.loaded, live.trans h.live, h.apart, h.canonical⟩

def plain (b : Address) (off len : Nat) : Access := ⟨address b off, len, none, none⟩
def loadAt (b : Address) (off len : Nat) (p : Address) : Access :=
  ⟨address b off, len, some (p, 8), none⟩

theorem address_branch (b : Address) (off len disp : Nat) :
    address b off + BitVec.ofNat 64 len + BitVec.ofNat 64 disp = address b (off + len + disp) := by
  rw [address_add, address_add]

theorem branch_at {b r : Address} {s : Cpu} {off : Nat}
    (ready : Ready b r s) (pc : s.rip = address b off) (cc : Cc) (len disp : Nat)
    (target : off + len + disp ∈ offsets) :
    step ⟨.jcc cc (Int.ofNat disp), len⟩ s =
      pcAt s (address b (if cc.eval s.flags then off + len + disp else off + len)) := by
  rw [branch _ _ _ _ ready.live (by
    rw [pc]
    change canonical (address b off + BitVec.ofNat 64 len + BitVec.ofNat 64 disp) = true
    rw [address_branch]
    exact ready.canonical _ target)]
  rw [pc]
  split
  · exact congrArg (pcAt s) (address_branch b off len disp)
  · simp [address_add]

def guardTrace (b : Address) (buf : Buffers) (flags : Word) : List Access :=
  [plain b 0 10, loadAt b 10 4 (address buf.stream 48), plain b 14 6, plain b 20 2] ++
  if flags &&& receiveDone = 0 then
    [loadAt b 22 8 (address buf.stream 328), plain b 30 2]
  else []

def guardDest (flags final : Word) : Nat :=
  if flags &&& receiveDone = 0 ∧ final = noFinal then 32 else 97

theorem jnz (f : Flags) : Cc.eval .ne f = !f.zf := rfl

theorem guard (b r : Address) (s : Cpu) (ready : Ready b r s) (pc : s.rip = address b 0) :
    let flags := s.mem.readSize .q (address (buffers s).stream 48)
    let final := s.mem.readSize .q (address (buffers s).stream 328)
    ∃ t, Walk b r (guardTrace b (buffers s) flags) s t ∧
      t.rip = address b (guardDest flags final) ∧ t.ms = none ∧
      t.mem = s.mem ∧ t.regs.r11 = maxWord ∧ t.regs.rax = flags ∧
      t.regs.rsp = s.regs.rsp ∧ preserved s t ∧ buffers t = buffers s := by
  intro flags final
  let q1 := move s .r11 maxWord (address b 10)
  let q2 := move q1 .rax flags (address b 14)
  let q3 := flagsAt q2.undefBit.2 (logicFlags q2 (flags &&& receiveDone)) (address b 20)
  have w0 : Walk b r [plain b 0 10] s q1 := by
    apply atStep ready pc (bs := [0x49, 0xbb, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x3f])
        (op := ⟨.mov .q (.reg .r11) (.imm 4611686018427387903),10⟩) (by exact List.Mem.head _)
    · simp [observe, plain, pc]
    · change step ⟨.mov .q (.reg .r11) (.imm (Int.ofNat 4611686018427387903)),10⟩ s = q1
      rw [immMov _ _ _ _ ready.live, pc, address_add]
      rfl
  have w1 : Walk b r [loadAt b 10 4 (address (buffers s).stream 48)] q1 q2 := by
    apply atStep (ready.same (t := q1) rfl rfl) (off := 10) rfl (bs := [0x48,0x8b,0x42,0x30])
        (op := ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 48}),4⟩) (by exact List.Mem.tail _ (List.Mem.head _))
    · simp [observe, loadAt, Ea.addr, Ea.offset, q1, move, Regs.get, Regs.set, address, buffers]
    · erw [load q1 .rax .rdx 48 4 ready.live]
      rw [show (↑(48 : Int) : Val) = 48#64 by decide]
      simp [q1, q2, flags, move, Regs.get, Regs.set, address, buffers, BitVec.add_assoc]
  have w2 : Walk b r [plain b 14 6] q2 q3 := by
    apply atStep (ready.same (t := q2) rfl rfl) (off := 14) rfl (bs := [0x48,0xa9,0,1,0,0])
        (op := ⟨.bin .test .q (.reg .rax) (.imm 256),6⟩) (by exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    · rfl
    · erw [test q2 .rax 256 6 ready.live]
      rw [show (↑(256 : Int) : Val) = receiveDone by decide]
      change flagsAt q2.undefBit.2 (logicFlags q2 (flags &&& receiveDone))
        (address b 14 + BitVec.ofNat 64 6) = q3
      rw [address_add]
  have clear : Cc.eval .ne q3.flags = !(flags &&& receiveDone == 0) := by
    rw [jnz]
    exact congrArg Bool.not (logicZero q2 _)
  let q4 := pcAt q3 (address b (if flags &&& receiveDone = 0 then 22 else 97))
  have w3 : Walk b r [plain b 20 2] q3 q4 := by
    apply atStep (ready.same (t := q3) rfl rfl) (off := 20) rfl (bs := [0x75,0x4b])
        (op := ⟨.jcc .ne 75,2⟩) (by exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    · rfl
    · change step ⟨.jcc .ne (Int.ofNat 75), 2⟩ q3 = q4
      rw [branch_at (off := 20) (ready.same (t := q3) rfl rfl) rfl .ne 2 75 (by decide), clear]
      by_cases h : flags &&& receiveDone = 0
      · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, if_false, q4, if_true]
      · have bit : (flags &&& receiveDone == 0) = false := by simpa using h
        simp only [bit, Bool.not_false, if_true, q4, h, if_false]
  by_cases h : flags &&& receiveDone = 0
  · let q5 := flagsAt q4 (Flags.sub .q final noFinal q4.flags) (address b 30)
    let t := pcAt q5 (address b (guardDest flags final))
    have p4 : q4.rip = address b 22 := by simp only [q4, pcAt, h, if_true]
    have w4 : Walk b r [loadAt b 22 8 (address (buffers s).stream 328)] q4 q5 := by
      apply atStep (ready.same (t := q4) rfl rfl) p4 (bs := [0x48,0x83,0xba,0x48,1,0,0,0xff])
          (op := ⟨.bin .cmp .q (.mem {base := some .rdx, disp := 328}) (.imm (-1)),8⟩) (by exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
      · simp only [observe, loadAt, p4, Ea.addr, Ea.offset, q4, q3, q2, q1, pcAt, flagsAt, move, Cpu.undefBit, Regs.get, Regs.set, address, buffers, h, if_true]
        simp
      · erw [memCmp q4 .rdx 328 (-1) 8 ready.live, p4, address_add]
        rw [show (↑(328 : Int) : Val) = 328#64 by decide,
          show (↑(-1 : Int) : Val) = noFinal by decide]
        simp [q5, q4, q3, q2, q1, final, pcAt, flagsAt, move, Cpu.undefBit, Regs.get, Regs.set, address, buffers, noFinal]
    have w5 : Walk b r [plain b 30 2] q5 t := by
      apply atStep (ready.same (t := q5) rfl rfl) (off := 30) rfl (bs := [0x75,0x41])
          (op := ⟨.jcc .ne 65,2⟩) (by exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
      · rfl
      · change step ⟨.jcc .ne (Int.ofNat 65), 2⟩ q5 = t
        rw [branch_at (off := 30) (ready.same (t := q5) rfl rfl) rfl .ne 2 65 (by decide), jnz]
        change pcAt q5 (address b (if !(Flags.sub .q final noFinal q4.flags).zf then 97 else 32)) = t
        rw [compareZero]
        by_cases hf : final = noFinal
        · simp only [hf, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, if_false,
            t, guardDest, h, and_self, if_true]
        · have bit : (final == noFinal) = false := by simpa using hf
          simp only [bit, Bool.not_false, if_true, t, guardDest, h, hf, and_false, if_false]
    refine ⟨t, ?_, rfl, ready.live, rfl, rfl, rfl, rfl, ?_, rfl⟩
    · simpa only [guardTrace, h, if_pos, if_neg, List.cons_append, List.nil_append] using w0.append (w1.append (w2.append (w3.append (w4.append w5))))
    · refine ⟨?_, rfl, rfl, rfl⟩
      intro reg rax rcx r8 r9 r10 r11 rsp
      simp [t, q5, q4, q3, q2, q1, pcAt, flagsAt, move, Cpu.undefBit, Regs.get, Regs.set]
      cases reg <;> simp_all
  · refine ⟨q4, ?_, ?_, ready.live, rfl, rfl, rfl, rfl, ?_, rfl⟩
    · simpa only [guardTrace, h, if_pos, if_neg, List.cons_append, List.nil_append] using w0.append (w1.append (w2.append w3))
    · simp only [q4, pcAt, guardDest, h, false_and, if_false]
    · refine ⟨?_, rfl, rfl, rfl⟩
      intro reg rax rcx r8 r9 r10 r11 rsp
      simp [q4, q3, q2, q1, pcAt, flagsAt, move, Cpu.undefBit, Regs.get, Regs.set]
      cases reg <;> simp_all

end Quic.StreamCredit.X86_64
