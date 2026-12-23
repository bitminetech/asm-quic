import Proofs.QuicUnprotectX86Guard
import Proofs.QuicUnprotectTransfer
import Expected.QuicUnprotectX86CopyEntry

namespace Quic.Unprotect.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Unprotect.Registered
open Quic.HkdfExtract (atByte within Delta inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}



structure Ready (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base + (if (pointers s).source.toNat % 8 = 0 then 91 else 127)
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = spot s 1624
  key : t.regs.rbx = s.regs.rdi
  buf : t.regs.rbp = s.regs.rsi
  pn : t.regs.r12 = s.regs.rdx
  work : t.mem.readSize .q (spot s 1632) = s.regs.r8
  fixed : Fixed s t.mem
  dst : t.regs.rdi = (pointers s).hp.sample
  src : t.regs.rsi = (pointers s).source
  len : t.regs.rdx = 16

theorem direction (x y : Val) (f : Flags) (b : Bool) (hx : x.toNat % 8 = 0) :
    Cc.ne.eval (Flags.logic .b ((x ||| y) &&& 7) b f) = decide (y.toNat % 8 ≠ 0) := by
  have mask (z : Val) : z &&& 7 = 0 ↔ z.toNat % 8 = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_and]
    change (z.toNat &&& (2^3-1)) = 0 ↔ _
    rw [Nat.and_two_pow_sub_one_eq_mod]
  have x0 := (mask x).mpr hx
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,ne_eq,←mask]
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask]
  have reduce (a b : BitVec 64) (h : a &&& 7 = 0) : (a ||| b) &&& 7 &&& 255 = b &&& 7 := by
    rw [BitVec.and_or_distrib_right,h,show (0:BitVec 64) = 0#64 from rfl,BitVec.zero_or,BitVec.and_assoc]
    rfl
  exact not_congr (congrArg (· = (0 : Val)) (reduce x y x0) |> Iff.of_eq)

def alignLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+58,5,[(.read,spot s 1632,8)]⟩,⟨base+63,7,[]⟩,⟨base+70,5,[]⟩,⟨base+75,5,[]⟩,
   ⟨base+80,3,[]⟩,⟨base+83,3,[]⟩,⟨base+86,3,[]⟩,⟨base+89,2,[]⟩]

theorem alignPath (e : Entry os base s) (h : Checked base s t) :
    ∃ u, Path base t (alignLog base s) u ∧ Ready base s u := by
  have code := h.fixed.code e
  let v58 := t
  have c58 := h.pc
  have p58 := single58 (s:=v58) code c58 h.live
  let v63 := op58 v58
  have c63 : v63.rip = base+63 := by
    change v58.rip+5 = _
    rw [c58,BitVec.add_assoc];rfl
  have p63 := single63 (s:=v63) code c63 h.live
  let v70 := op63 v63
  have c70 : v70.rip = base+70 := by
    change v63.rip+7 = _
    rw [c63,BitVec.add_assoc];rfl
  have p70 := single70 (s:=v70) code c70 h.live
  let v75 := op70 v70
  have c75 : v75.rip = base+75 := by
    change v70.rip+5 = _
    rw [c70,BitVec.add_assoc];rfl
  have p75 := single75 (s:=v75) code c75 h.live
  let v80 := op75 v75
  have c80 : v80.rip = base+80 := by
    change v75.rip+5 = _
    rw [c75,BitVec.add_assoc];rfl
  have p80 := single80 (s:=v80) code c80 h.live
  let v83 := op80 v80
  have c83 : v83.rip = base+83 := by
    change v80.rip+3 = _
    rw [c80,BitVec.add_assoc];rfl
  have p83 := single83 (s:=v83) code c83 h.live
  let v86 := op83 v83
  have c86 : v86.rip = base+86 := by
    change v83.rip+3 = _
    rw [c83,BitVec.add_assoc];rfl
  have p86 := single86 (s:=v86) code c86 h.live
  let v89 := op86 v86
  have c89 : v89.rip = base+89 := by
    change v86.rip+3 = _
    rw [c86,BitVec.add_assoc];rfl
  have p89 := single89 (s:=v89) code c89 h.live
  have sp : t.regs.rsp = spot s 1624 := by rw [h.sp];unfold spot bottom atByte;bv_omega
  have addr : t.regs.rsp+8 = spot s 1632 := by rw [sp];exact plus _ 1624 8
  change Path base t [⟨base+58,5,[(.read,t.regs.rsp+8,8)]⟩] _ at p58
  rw [addr] at p58
  have dst : v89.regs.rdi = (pointers s).hp.sample := by
    change t.mem.readSize .q (t.regs.rsp+8)+3368 = _
    rw [addr,h.work];rfl
  have src : v89.regs.rsi = (pointers s).source := by
    change t.regs.rbp+t.regs.r12+4 = _
    rw [h.buf,h.pn];rfl
  have flag : Cc.ne.eval v89.flags = decide ((pointers s).source.toNat % 8 ≠ 0) := by
    rw [←src]
    exact direction v89.regs.rdi v89.regs.rsi v86.flags v86.undefBit.1
      (dst.symm ▸ (e.buffers.child (Nat.le_refl _)).sampleAligned)
  have can : canonical (base+127) = true := e.codeValid 127 (by decide)
  rw [op89,flag,c89] at p89
  by_cases yes : (pointers s).source.toNat % 8 = 0
  · simp only [yes,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,if_false] at p89
    refine ⟨_,(p58.trans (p63.trans (p70.trans (p75.trans (p80.trans (p83.trans (p86.trans p89))))))),?_,h.live,h.df,sp,h.key,h.buf,h.pn,h.work,h.fixed,dst,src,rfl⟩
    rw [if_pos yes];change base+89+2 = _;rw [BitVec.add_assoc];rfl
  · simp only [ne_eq,yes,not_false_eq_true,decide_true,if_true,BitVec.add_assoc] at p89
    change Path base v89 _ (v89.setRipChecked (base+127)) at p89
    simp only [Cpu.setRipChecked,can,if_true] at p89
    refine ⟨_,(p58.trans (p63.trans (p70.trans (p75.trans (p80.trans (p83.trans (p86.trans p89))))))),?_,h.live,h.df,sp,h.key,h.buf,h.pn,h.work,h.fixed,dst,src,rfl⟩
    rw [if_neg yes]

end Quic.Unprotect.X86_64
