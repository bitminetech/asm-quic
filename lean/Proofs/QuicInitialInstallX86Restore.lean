import Proofs.QuicInitialInstallX86Prefix
namespace Quic.InitialInstall.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialInstall.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val}


variable {i j k n : Nat} {m l : Mem} {q : Bool} {v p x : Val}

set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, *]))

def op242 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+152}, flags := Flags.add .q s.regs.rsp (152) s.flags, rip := s.rip+7#64}

theorem single242 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+242) (live : s.ms = none) :
    Path base s [⟨base+242,7,[]⟩] (op242 s) := by
  have h : step ⟨.bin .add .q (.reg .rsp) (.imm 152), 7⟩ s = op242 s := by
    evaluateScalar op242
    all_goals try rfl
  have p := one (off := 242) code (by decide +kernel) pc live (dec242 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def Stable (s : Cpu) (m : Mem) :=
  ∀ a, free s a ∨ (s.regs.rsp.toNat-48 ≤ a.toNat ∧ a.toNat < s.regs.rsp.toNat+8) →
    m.read a = (spills s 6).read a

theorem Stable.code (h : Stable s m) (e : Entry os base s) :
    readsImage m.read base (x86Image (win os)) := by
  intro i hi
  exact (h _ (.inl (e.codeSeparate i (by rwa [imageLength] at hi)))).trans
    (prologueImage e 6 (by decide) _ hi)

theorem Stable.spill (h : Stable s m) (e : Entry os base s) (hi : i ≤ 6) :
    m.readSize .q (spillAddress s i) = (spills s 6).readSize .q (spillAddress s i) := by
  apply read_word_unchanged
  intro j hj
  have k := slotByte e (n:=i) (by omega) hj
  have lo := e.stackLower
  exact h _ (.inr (by omega))

theorem Stable.stack (h : Stable s m) (e : Entry os base s) :
    (∀ i < 6, m.readSize .q (spillAddress s (i+1)) = s.regs.get (spillRegister i)) ∧
    m.readSize .q s.regs.rsp = returnPC s := by
  refine ⟨fun i hi => (h.spill e (i:=i+1) hi).trans (savedWord e 6 (by decide) hi),?_⟩
  have k := h.spill e (i:=0) (by decide)
  simp [spillAddress] at k
  refine k.trans ?_
  apply read_word_unchanged
  intro j hj
  apply prologueAway e 6 (by decide)
  have := e.stackLower
  have := e.stackUpper
  unfold outside
  rw [offset_nat _ _ (by omega)]
  omega

structure Back (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base+242
  live : t.ms = none
  sp : t.regs.rsp = s.regs.rsp-200
  stable : Stable s t.mem

def popLog (base sp : Val) : List Event :=
  [⟨base+242,7,[]⟩,
   ⟨base+249,2,[(.read,sp-48,8)]⟩,
   ⟨base+251,2,[(.read,sp-40,8)]⟩,
   ⟨base+253,2,[(.read,sp-32,8)]⟩,
   ⟨base+255,2,[(.read,sp-24,8)]⟩,
   ⟨base+257,1,[(.read,sp-16,8)]⟩,
   ⟨base+258,1,[(.read,sp-8,8)]⟩,
   ⟨base+259,1,[(.read,sp,8)]⟩]

theorem restorePath (e : Entry os base s) (h : Back base s t) :
    ∃ v, Path base t (popLog base s.regs.rsp) v ∧ v.mem = t.mem ∧
      v.regs.rsp = s.regs.rsp + 8 ∧ v.rip = returnPC s ∧ v.ms = none ∧
      nonvolatile v = nonvolatile s ∧ v.regs.rax = t.regs.rax ∧ v.flags.df = t.flags.df := by
  have first := single242 (s:=t) (h.stable.code e) h.pc h.live
  let t0 := op242 t
  have sp0 : t0.regs.rsp = s.regs.rsp - 48 := by
    change t.regs.rsp + 152 = _
    rw [h.sp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have pc0 : t0.rip = base+249 := by
    change t.rip+7 = _
    rw [h.pc,BitVec.add_assoc];rfl
  let t1 := {t0 with regs := {t0.regs with rsp := s.regs.rsp - 40, r15 := s.regs.r15}, rip := base+251}
  have step0 : step ⟨.pop .q (.reg .r15), 2⟩ t0 = t1 := by
    rw [pop_effect t0 _ _ h.live,sp0,pc0]
    have read : t0.mem.readSize .q (s.regs.rsp-48) = s.regs.r15 := (h.stable.stack e).1 5 (by decide)
    rw [read,show s.regs.rsp-48+8#64 = s.regs.rsp-40 by
      rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl,BitVec.add_assoc]
    rfl
  have h0 := one (s:=t0) (off:=249) (h.stable.code e) (by decide +kernel) pc0 h.live (dec249 (win os)) step0
  unfold observe at h0
  rw [pc0,sp0] at h0
  have pc1 : t1.rip = base+251 := rfl
  have sp1 : t1.regs.rsp = s.regs.rsp - 40 := rfl
  let t2 := {t1 with regs := {t1.regs with rsp := s.regs.rsp - 32, r14 := s.regs.r14}, rip := base+253}
  have step1 : step ⟨.pop .q (.reg .r14), 2⟩ t1 = t2 := by
    rw [pop_effect t1 _ _ h.live,sp1,pc1]
    have read : t1.mem.readSize .q (s.regs.rsp-40) = s.regs.r14 := (h.stable.stack e).1 4 (by decide)
    rw [read,show s.regs.rsp-40+8#64 = s.regs.rsp-32 by
      rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl,BitVec.add_assoc]
    rfl
  have h1 := one (s:=t1) (off:=251) (h.stable.code e) (by decide +kernel) pc1 h.live (dec251 (win os)) step1
  unfold observe at h1
  rw [pc1,sp1] at h1
  have pc2 : t2.rip = base+253 := rfl
  have sp2 : t2.regs.rsp = s.regs.rsp - 32 := rfl
  let t3 := {t2 with regs := {t2.regs with rsp := s.regs.rsp - 24, r13 := s.regs.r13}, rip := base+255}
  have step2 : step ⟨.pop .q (.reg .r13), 2⟩ t2 = t3 := by
    rw [pop_effect t2 _ _ h.live,sp2,pc2]
    have read : t2.mem.readSize .q (s.regs.rsp-32) = s.regs.r13 := (h.stable.stack e).1 3 (by decide)
    rw [read,show s.regs.rsp-32+8#64 = s.regs.rsp-24 by
      rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl,BitVec.add_assoc]
    rfl
  have h2 := one (s:=t2) (off:=253) (h.stable.code e) (by decide +kernel) pc2 h.live (dec253 (win os)) step2
  unfold observe at h2
  rw [pc2,sp2] at h2
  have pc3 : t3.rip = base+255 := rfl
  have sp3 : t3.regs.rsp = s.regs.rsp - 24 := rfl
  let t4 := {t3 with regs := {t3.regs with rsp := s.regs.rsp - 16, r12 := s.regs.r12}, rip := base+257}
  have step3 : step ⟨.pop .q (.reg .r12), 2⟩ t3 = t4 := by
    rw [pop_effect t3 _ _ h.live,sp3,pc3]
    have read : t3.mem.readSize .q (s.regs.rsp-24) = s.regs.r12 := (h.stable.stack e).1 2 (by decide)
    rw [read,show s.regs.rsp-24+8#64 = s.regs.rsp-16 by
      rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl,BitVec.add_assoc]
    rfl
  have h3 := one (s:=t3) (off:=255) (h.stable.code e) (by decide +kernel) pc3 h.live (dec255 (win os)) step3
  unfold observe at h3
  rw [pc3,sp3] at h3
  have pc4 : t4.rip = base+257 := rfl
  have sp4 : t4.regs.rsp = s.regs.rsp - 16 := rfl
  let t5 := {t4 with regs := {t4.regs with rsp := s.regs.rsp - 8, rbp := s.regs.rbp}, rip := base+258}
  have step4 : step ⟨.pop .q (.reg .rbp), 1⟩ t4 = t5 := by
    rw [pop_effect t4 _ _ h.live,sp4,pc4]
    have read : t4.mem.readSize .q (s.regs.rsp-16) = s.regs.rbp := (h.stable.stack e).1 1 (by decide)
    rw [read,show s.regs.rsp-16+8#64 = s.regs.rsp-8 by
      rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl,BitVec.add_assoc]
    rfl
  have h4 := one (s:=t4) (off:=257) (h.stable.code e) (by decide +kernel) pc4 h.live (dec257 (win os)) step4
  unfold observe at h4
  rw [pc4,sp4] at h4
  have pc5 : t5.rip = base+258 := rfl
  have sp5 : t5.regs.rsp = s.regs.rsp - 8 := rfl
  let t6 := {t5 with regs := {t5.regs with rsp := s.regs.rsp, rbx := s.regs.rbx}, rip := base+259}
  have step5 : step ⟨.pop .q (.reg .rbx), 1⟩ t5 = t6 := by
    rw [pop_effect t5 _ _ h.live,sp5,pc5]
    have read : t5.mem.readSize .q (s.regs.rsp-8) = s.regs.rbx := (h.stable.stack e).1 0 (by decide)
    rw [read,show s.regs.rsp-8+8#64 = s.regs.rsp by
      exact BitVec.sub_add_cancel _ _,BitVec.add_assoc]
    rfl
  have h5 := one (s:=t5) (off:=258) (h.stable.code e) (by decide +kernel) pc5 h.live (dec258 (win os)) step5
  unfold observe at h5
  rw [pc5,sp5] at h5
  have pc6 : t6.rip = base+259 := rfl
  have sp6 : t6.regs.rsp = s.regs.rsp := rfl
  let v := (t6.setReg .q .rsp (s.regs.rsp+8#64)).setRip (returnPC s)
  have ret : continuation t6 = returnPC s := (h.stable.stack e).2
  have exec : step ⟨.ret,1⟩ t6 = v := by
    rw [return_effect t6 h.live (by rw [ret];exact e.ret),ret,sp6]
  have last := one (s:=t6) (off:=259) (h.stable.code e) (by decide +kernel) pc6 h.live (dec259 (win os)) exec
  unfold observe at last
  rw [pc6,sp6] at last
  exact ⟨v,first.trans (h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans last)))))),
    rfl,rfl,rfl,h.live,rfl,rfl,rfl⟩

#print axioms restorePath
end Quic.InitialInstall.X86_64
