import Proofs.QuicV2X86_64Leaf
import Proofs.QuicV2X86_64Path

namespace Quic.V2.X86_64
open X86
open Quic.Vget (TraceEvent Apart relativeAddress wireBytes)
open Quic.Vget.X86_64 (OS ambient)
open Registered (Public)

set_option maxHeartbeats 5800000
set_option maxRecDepth 9600
set_option linter.unusedSimpArgs false

theorem cmpB (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a.toNat < b.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.subCF, Value.uval, Value.trunc_q]

theorem cmpAE (a b : Val) (f : Flags) :
    Cc.eval .ae (Flags.sub .q a b f) = decide (¬ a.toNat < b.toNat) := by
  change (!(Cc.eval .b (Flags.sub .q a b f))) = _
  rw [cmpB,decide_not]

theorem cmpNE (a b : Val) (f : Flags) :
    Cc.eval .ne (Flags.sub .q a b f) = decide (a.toNat ≠ b.toNat) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, Value.trunc_q, Value.isZero]
  apply Bool.eq_iff_iff.mpr
  simp [beq_iff_eq, ← BitVec.toNat_inj]
  bv_omega

theorem cmpA (a b : Val) (f : Flags) :
    Cc.eval .a (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  change (!(Cc.eval .b (Flags.sub .q a b f)) && Cc.eval .ne (Flags.sub .q a b f)) = _
  rw [cmpB, cmpNE]
  by_cases h : b.toNat < a.toNat
  · simp [h, show ¬a.toNat < b.toNat from by omega, show a.toNat ≠ b.toNat from by omega]
  · by_cases h' : a.toNat < b.toNat
    · simp [h, h']
    · simp [h, h', show a.toNat = b.toNat from by omega]

theorem testE (w : Val) (u : Bool) (f : Flags) :
    Cc.eval .e (Flags.logic .q w u f) = decide (w = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero]

theorem testNE (w : Val) (u : Bool) (f : Flags) :
    Cc.eval .ne (Flags.logic .q w u f) = decide (w ≠ 0) := by
  change (!(Cc.eval .e (Flags.logic .q w u f))) = _
  rw [testE,decide_not]

variable {os : OS} {a : Call os} {s t : Cpu} {k : Public}

def tested (k : Public) (s : Cpu) :=
  {(logic s .q s.regs.rax) with rip := if s.regs.rax ≠ 0 then k.base+204 else k.base+45}

theorem testWalk (k : Public) (s : Cpu) (pc : s.rip = k.base+36) :
    walk k (testRows k) s (tested k s) := by
  simp (config := {decide := true}) [testRows,tested,walk,bare,read,write,ReturnCanonical,observe,selected,encodings,site,offsets,scalar,atOffset,Regs.get,Regs.set,Ea.addr,Ea.offset,Scale.toVal,logic,Cpu.undefBit,Oracle.draw,BitVec.add_assoc,pc,testNE]

def dispatchCpu (k : Public) (s : Cpu) :=
  let p := s.mem.readSize .q (s.regs.rsp+48)+s.regs.rbx
  {s with
    regs := {s.regs with r13 := s.mem.readSize .q (s.regs.rsp+56),rdi := p,rsi := s.regs.rbp}
    rip := if ¬ p.toNat < s.regs.rbp.toNat then k.base+169 else k.base+66
    flags := Flags.sub .q p s.regs.rbp (Flags.add .q (s.mem.readSize .q (s.regs.rsp+48)) s.regs.rbx s.flags)}

theorem dispatchWalk (k : Public) (s : Cpu) (pc : s.rip = k.base+45) (sp : s.regs.rsp = fp k+8) :
    walk k (dispatchRows k) s (dispatchCpu k s) := by
  simp (config := {decide := true}) [dispatchRows,dispatchCpu,walk,bare,read,write,ReturnCanonical,observe,selected,encodings,site,offsets,scalar,atOffset,Regs.get,Regs.set,Ea.addr,Ea.offset,Scale.toVal,logic,Cpu.undefBit,Oracle.draw,BitVec.add_assoc,pc,sp,cmpAE]
  all_goals split <;> rename_i h <;> simp_all [Value.uval,Value.trunc_q]

end Quic.V2.X86_64
