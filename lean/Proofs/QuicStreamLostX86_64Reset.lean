import Proofs.QuicStreamLostX86_64Read
namespace Quic.StreamLoss.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}

theorem shortJump {j yes : Nat} {data : Bytes} (cc : Cc) (disp : Val) (P : Prop) [Decidable P]
    (h : At c data j s) (idx : Nat) (hi : idx < encodings.length) (pc : off ⟨idx,hi⟩ = j)
    (dec : inst ⟨idx,hi⟩ = ⟨.jcc cc disp,2⟩)
    (target : Offset c.d.b.entry j + 2#64 + disp = Offset c.d.b.entry yes)
    (valid : yes < 127) (flag : cc.eval s.flags = true ↔ P) :
    let t := {s with rip := Offset c.d.b.entry (if P then yes else j+2)}
    Route c s [cpu c.d.key j 2 none none] t ∧ At c data (if P then yes else j+2) t := by
  subst j
  refine ⟨tick hi h.2 h.1.live h.1.code.caller dec ?_ ?_ ?_,
    ⟨h.1.view,h.1.code,h.1.frame,h.1.live,h.1.sp,h.1.ambient⟩,rfl⟩
  · change (s.rip,2,none,none) = (_ : Access)
    rw [h.2];rfl
  · simp [Safe]
  · have canon : canonical (Offset c.d.b.entry yes) = true := canonicalAt c yes valid
    have no : s.rip + 2#64 = Offset c.d.b.entry (off ⟨idx,hi⟩+2) := by rw [h.2];exact offPlus _ _ 2
    by_cases ok : P
    · simp [step,Cpu.stopped,h.1.live,Op.lockIllegal,flag.mpr ok,Cpu.setRipChecked,h.2,target,canon,ok]
    · simp [step,Cpu.stopped,h.1.live,Op.lockIllegal,Bool.eq_false_iff.mpr (mt flag.mp ok),Cpu.setRip,no,ok]

theorem resetBit (m : Mem) (a : Val) :
    ((m.readSize .d a &&& 2048#64) &&& 4294967295#64) = 0 ↔
      (m.readSize .q a).getLsbD 11 = false := by
  have low : (m.readSize .d a).getLsbD 11 = (m.readSize .q a).getLsbD 11 := by
    simp [Mem.readSize,Mem.readN,Size.bytes,BitVec.getLsbD_shiftLeft]
  rw [← low]
  constructor
  · intro eq
    have bit := congrArg (fun v : Val => v.getLsbD 11) eq
    simpa using bit
  · intro b
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases eq : i = 11
    · subst i;simp;exact b
    · have z : (2048#64).getLsbD i = false := by
        have all : ∀ j : Fin 64, j.val ≠ 11 → (2048#64).getLsbD j.val = false := by decide +kernel
        exact all ⟨i,hi⟩ eq
      simp [z]

structure Inputs (c : Call os) (s : Cpu) : Prop where
  state : s.regs.rbp = c.d.b.state
  first : s.regs.r12 = c.d.q.first
  stop : s.regs.r13 = c.d.q.stop
  zero : s.regs.rax = 0

theorem testReset (h : At c c.d.m 26 s) (g : Inputs c s) :
    ∃ t, At c c.d.m (if c.d.key.reset then 112 else 35) t ∧ Inputs c t ∧
      t.regs.rsi = s.regs.rsi ∧
      Route c s [cpu c.d.key 26 7 (some (Offset c.d.b.state 48,4)) none,
        cpu c.d.key 33 2 none none] t := by
  let a := Offset c.d.b.state 48
  let b := {s.undefBit.2 with flags := Flags.logic .d (s.mem.readSize .d a &&& 2048) s.undefBit.1 s.undefBit.2.flags,rip := s.rip+7}
  have mid : Route c s [cpu c.d.key 26 7 (some (a,4)) none] b := by
    refine tick (i := 11) (op := ⟨.bin .test .d (.mem {base := some .rbp,disp := 48}) (.imm 2048),7⟩)
      (by decide) h.2 h.1.live h.1.code.caller rfl ?_ ?_ ?_
    · simp [observe,Ea.addr,Ea.offset,Regs.get,g.state,h.2,a,Offset];rfl
    · have scope : inside c.d.b.ram a 4 :=
        HeapAlloc.Registered.inside_offset c.d.valid.state (d := 48) (w := 4) (by decide : 48+4 ≤ 352) (by decide)
      exact ⟨fun _ z => by cases z;exact .inl scope,fun _ z => by cases z⟩
    · simp [b,a,Offset,step,Cpu.stopped,h.1.live,Op.lockIllegal,wellFormed2,Operand.isMem,
        Cpu.readOperand,Cpu.readMem,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Regs.get,Value.trunc,
        Size.mask,Cpu.undefBit,g.state,Ea.addr,Ea.offset,BitVec.and_assoc]
  have flag : Cc.eval .ne b.flags = true ↔ c.d.key.reset = true := by
    have z := resetBit s.mem a
    have val : s.mem.readSize .q a = c.d.s.flags := WordAt.read h.1.view.flagsAt
    rw [val] at z
    simp [b,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,
      beq_iff_eq,Data.key,StreamLost.State.reset]
    simpa using (not_congr z)
  have hb : At c c.d.m 33 b := by
    refine ⟨⟨h.1.view,h.1.code,h.1.frame,h.1.live,h.1.sp,h.1.ambient⟩,?_⟩
    change s.rip+7 = _;rw [h.2];exact offPlus _ 26 7
  obtain ⟨last,ht⟩ := shortJump (yes := 112) .ne 77 (c.d.key.reset = true) hb 12
    (by decide) rfl rfl (by unfold Offset;bv_omega) (by decide) flag
  exact ⟨_,ht,⟨g.state,g.first,g.stop,g.zero⟩,rfl,mid.cons last⟩

theorem clearAt {a : Cpu} (h3 : At c c.d.m 24 a) :
    Route c a [cpu c.d.key 24 2 none none] (clearedA a) ∧ At c c.d.m 26 (clearedA a) := by
  have step : Route c a [cpu c.d.key 24 2 none none] (clearedA a) := by
    refine tick (i := 10) (op := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩)
      (by decide) h3.2 h3.1.live h3.1.code.caller rfl ?_ ?_ (clearRax _ h3.1.live)
    · change (a.rip,2,none,none) = (_ : Access);rw [h3.2];rfl
    · simp [Safe]
  have h4 : At c c.d.m 26 (clearedA a) := by
    refine ⟨⟨h3.1.view,h3.1.code,h3.1.frame,h3.1.live,h3.1.sp,h3.1.ambient⟩,?_⟩
    change a.rip+2 = _;rw [h3.2];exact offPlus _ 24 2
  exact ⟨step,h4⟩

theorem resetBlock (h : At c c.d.m 14 s) (slot : s.regs.rdi = c.d.b.state)
    (req : s.regs.rsi = c.d.b.request) :
    ∃ t, At c c.d.m (if c.d.key.reset then 112 else 35) t ∧ Inputs c t ∧
      t.regs.rsi = c.d.b.request ∧ Route c s (resetEvents c.d.key) t := by
  obtain ⟨p1,h1⟩ := moveAt .rbp .rdi h 7 (by decide) rfl rfl (x := c.d.b.state) slot rfl
  obtain ⟨p2,h2⟩ := loadAt .r12 .rsi 0 3 h1 8 (by decide) rfl rfl
    (by change s.regs.rsi + 0 = _;rw [req];exact BitVec.add_zero _) h1.1.view.first rfl
  obtain ⟨p3,h3⟩ := loadAt .r13 .rsi 8 4 h2 9 (by decide) rfl rfl
    (by change s.regs.rsi + 8 = _;rw [req];rfl) h2.1.view.stop rfl
  obtain ⟨step,h4⟩ := clearAt h3
  obtain ⟨_,done,g,arg,tail⟩ := testReset h4 ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨_,done,g,arg.trans req,p1.cons (p2.cons (p3.cons (step.cons tail)))⟩

end Quic.StreamLoss.X86_64
