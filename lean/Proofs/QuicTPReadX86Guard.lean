import Proofs.QuicTPReadX86LoopAt

namespace Quic.TPRead.X86_64

open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, *]))

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : Cpu}


theorem unsignedCarry (x y : Val) (f : Flags) :
    Cc.ae.eval (Flags.sub .q x y f) = decide (y.toNat ≤ x.toNat) := by
  have cf : (Flags.sub .q x y f).cf = decide (x.toNat < y.toNat) := by
    simp [Flags.sub,Flags.subCF,Flags.fromResult,Value.uval]
  simp only [Cc.eval,cf]
  by_cases h : y.toNat ≤ x.toNat
  · simp [h,show ¬ x.toNat < y.toNat by omega]
  · simp [h,show x.toNat < y.toNat by omega]

def cmpCursor (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r12 s.regs.r13 s.flags, rip := s.rip+3}

def branchCursor (s : Cpu) : Cpu :=
  {s with rip := if Cc.ae.eval s.flags then s.rip+6+1201 else s.rip+6}

theorem cmpPath (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 108) :
    Path engine os.profile a.b [⟨a.b.entry+108,3,[]⟩] s (cmpCursor s) := by
  have r : Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .r12) (.reg .r13), 3⟩] s (cmpCursor s) := by
    apply wrapperAt e.geometry (size os _) 108 ⟨.bin .cmp .q (.reg .r12) (.reg .r13), 3⟩
      (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
    evaluateScalar cmpCursor
    all_goals try rfl
  simpa [observe,pc] using r

theorem branchPath (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 111) :
    Path engine os.profile a.b [⟨a.b.entry+111,6,[]⟩] s (branchCursor s) := by
  have r : Path engine os.profile a.b [observe s ⟨.jcc .ae 1201, 6⟩] s (branchCursor s) := by
    apply wrapperAt e.geometry (size os _) 111 ⟨.jcc .ae 1201, 6⟩
      (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
    have canon : canonical (a.b.entry+111#64+6#64+1201#64) = true := by
      simp only [BitVec.add_assoc]
      exact (e.executable _ (e.geometry.site (d := 1318) (by rw [size os]; decide))).2
    evaluateScalar branchCursor
    all_goals split <;> first | rfl | exact if_pos canon
  simpa [observe,pc] using r

def guardLog (b : Buffers) : List Event := [⟨b.entry+108,3,[]⟩,⟨b.entry+111,6,[]⟩]

theorem loopGuard {cur : Address} {wire : Wire} {q : Pending} (e : Loaded l a)
    (h : LoopAt a s 108 cur wire q) (c : Children Cpu) :
    ∃ t, Route engine os.profile a.b c ((guardLog a.b).map Observation.step) s t ∧
      LoopAt a t (if wire.length = 0 then 1318 else 117) cur wire q := by
  let u := cmpCursor s
  have pc : u.rip = a.b.entry + 111 := by
    change s.rip + 3 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have p := (cmpPath e h.frame h.live h.pc).append
    (branchPath (s := u) e (h.frame.sameMem rfl) h.live pc)
  have scope : Scoped os.profile a.b (guardLog a.b) :=
    .cons (e.geometry.observed (d := 108) (by rw [size os];decide) (by decide) noAccess)
      (.cons (e.geometry.observed (d := 111) (by rw [size os];decide) (by decide) noAccess) .empty)
  have cond : Cc.ae.eval u.flags = decide (a.b.stop.toNat ≤ cur.toNat) := by
    change Cc.ae.eval (Flags.sub .q s.regs.r12 s.regs.r13 s.flags) = _
    rw [unsignedCarry,h.cursor,h.stop]
  have high := h.mem.unread.stop
  refine ⟨branchCursor u,.block p scope,h.frame.sameMem rfl,h.live,?_,h.sp,h.conn,h.cursor,h.stop,h.stage,h.df,h.ambient,h.mem⟩
  change (if Cc.ae.eval u.flags then u.rip+6+1201 else u.rip+6) = _
  rw [cond,pc]
  by_cases done : wire.length = 0
  · simp only [done,if_true,show a.b.stop.toNat ≤ cur.toNat by omega,decide_true,BitVec.add_assoc]
    rfl
  · simp only [done,if_false,show ¬ a.b.stop.toNat ≤ cur.toNat by omega,decide_false,Bool.false_eq_true,BitVec.add_assoc]
    rfl

end Quic.TPRead.X86_64
