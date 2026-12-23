import Proofs.QuicUnprotectFields
import Proofs.QuicUnprotectX86Pair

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



open Crypto.Baseline (Authority)
variable {auth : Authority}


theorem readByte (m : Mem) (a : Val) : m.readSize .b a = (m.read a).setWidth 64 := by
  simp [Mem.readSize,Mem.readN,Size.bytes]

def mix (x y : Val) :=
  Value.writeView .b (Value.trunc .b x) (Value.trunc .b (Value.trunc .b (Value.trunc .b x) ^^^ y))

theorem truncate_byte (x : BitVec 8) : x.setWidth 64 &&& 255#64 = x.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_setWidth]
  change (x.toNat%2^64 &&& (2^8-1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod];omega

theorem xwidth (x y : BitVec 8) :
    Value.trunc .d (Value.trunc .d (mix (x.setWidth 64) (y.setWidth 64) &&& 3)+1) = lowWidth x y := by
  simp [mix,Value.trunc,Value.writeView,Size.mask,lowWidth,BitVec.and_assoc]
  rw [truncate_byte]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and,BitVec.toNat_add]
  generalize (x.setWidth 64 ^^^ y.setWidth 64).toNat = z
  change (((z &&& (2^2-1)) + 1) % 2^64 &&& (2^32-1)) = ((z &&& (2^2-1)) + 1) % 2^64
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.and_two_pow_sub_one_eq_mod];omega

#print axioms xwidth

structure Sized (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base+188
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = spot s 1624
  buf : t.regs.rbp = s.regs.rsi
  pn : t.regs.r12 = s.regs.rdx
  work : t.mem.readSize .q (spot s 1632) = s.regs.r8
  width : t.regs.rax = size (pointers s) s.mem.read
  stable : Stable s t.mem
  masked : Masked (bottom s) 1736 (pointers s) s.mem.read t.mem.read

def widthLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+163,3,[]⟩,⟨base+166,2,[]⟩,⟨base+168,4,[(.read,s.regs.rsi,1)]⟩,
    ⟨base+172,5,[(.read,spot s 1632,8)]⟩,⟨base+177,6,[(.read,s.regs.r8+3384,1)]⟩,
    ⟨base+183,3,[]⟩,⟨base+186,2,[]⟩]

theorem widthPath (e : Entry os base s) (h : Resumed base s t) (fit : (pointers s).fits) :
    ∃ u, Path base t (widthLog base s) u ∧ Sized base s u := by
  let v163 := t
  have c163 := h.pc
  have code := h.stable.code e
  have p163 := single163 (s:=v163) code c163 h.live
  let v166 := op163 v163
  have c166 : v166.rip = base+166 := by
    change v163.rip+3 = _
    rw [c163,BitVec.add_assoc];rfl
  have p166 := single166 (s:=v166) code c166 h.live
  have zero : Cc.ne.eval v166.flags = false := by
    change Cc.ne.eval (Flags.logic .q t.regs.rax t.undefBit.1 t.flags) = _
    rw [h.zero];rfl
  rw [op166,zero,if_neg (by decide : ¬false = true)] at p166
  let v168 := {v166 with rip := v166.rip+2#64}
  have c168 : v168.rip = base+168 := by
    change v166.rip+2 = _
    rw [c166,BitVec.add_assoc];rfl
  have p168 := single168 (s:=v168) code c168 h.live
  let v172 := op168 v168
  have c172 : v172.rip = base+172 := by
    change v168.rip+4 = _
    rw [c168,BitVec.add_assoc];rfl
  have p172 := single172 (s:=v172) code c172 h.live
  let v177 := op172 v172
  have c177 : v177.rip = base+177 := by
    change v172.rip+5 = _
    rw [c172,BitVec.add_assoc];rfl
  have p177 := single177 (s:=v177) code c177 h.live
  let v183 := op177 v177
  have c183 : v183.rip = base+183 := by
    change v177.rip+6 = _
    rw [c177,BitVec.add_assoc];rfl
  have p183 := single183 (s:=v183) code c183 h.live
  let v186 := op183 v183
  have c186 : v186.rip = base+186 := by
    change v183.rip+3 = _
    rw [c183,BitVec.add_assoc];rfl
  have p186 := single186 (s:=v186) code c186 h.live
  let v188 := op186 v186
  have c188 : v188.rip = base+188 := by
    change v186.rip+2 = _
    rw [c186,BitVec.add_assoc];rfl
  have ptr : t.regs.rsp+8 = spot s 1632 := by rw [h.sp];exact plus _ 1624 8
  have rcx : v177.regs.rcx = s.regs.r8 := by
    change t.mem.readSize .q (t.regs.rsp+8) = _
    rw [ptr,h.work]
  change Path _ _ [⟨base+168,4,[(.read,t.regs.rbp,1)]⟩] _ at p168
  change Path _ _ [⟨base+172,5,[(.read,t.regs.rsp+8,8)]⟩] _ at p172
  rw [h.buf] at p168
  rw [ptr] at p172
  rw [rcx] at p177
  refine ⟨v188,(p163.trans (p166.trans (p168.trans (p172.trans (p177.trans (p183.trans p186)))))),c188,h.live,h.df,h.sp,h.buf,h.pn,h.work,?_,h.stable,h.masked⟩
  change Value.trunc .d (Value.trunc .d (mix (t.mem.readSize .b t.regs.rbp)
    (t.mem.readSize .b (v177.regs.rcx+3384)) &&& 3)+1) = _
  rw [h.buf,rcx,readByte,readByte,xwidth]
  exact h.masked.width e.buffers fit

#print axioms widthPath
end Quic.Unprotect.X86_64
