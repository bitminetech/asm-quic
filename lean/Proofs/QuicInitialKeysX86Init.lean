import Proofs.QuicInitialKeysX86Zone

namespace Quic.InitialKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialKeys.Registered
open Quic.HkdfExtract (atByte within inside plus Delta)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

theorem different (a b : Val) (f : Flags) :
    Cc.ne.eval (Flags.sub .q a b f) = decide (a ≠ b) := by
  have mask (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  apply Bool.eq_iff_iff.mpr
  simp [Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,mask]
  bv_omega

theorem unsignedGE (a b : Val) (f : Flags) :
    Cc.ae.eval (Flags.sub .q a b f) = decide (b.toNat ≤ a.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.sub,Flags.subCF,Value.uval,Value.trunc_q]

theorem unsignedHi (a b : Val) (f : Flags) :
    Cc.a.eval (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  have h := different a b f
  have k := unsignedGE a b f
  change (!((Flags.sub .q a b f).zf)) = _ at h
  change (!((Flags.sub .q a b f).cf)) = _ at k
  change ((!((Flags.sub .q a b f).cf)) && (!((Flags.sub .q a b f).zf))) = _
  rw [h,k]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,ne_eq,←BitVec.toNat_inj]
  omega

def initLog (base : Val) (s : Cpu) :=
  (saveLog base s.regs.rsp 6 ++ [⟨base+10,4,[]⟩]) ++
  [⟨base+14,3,[]⟩,⟨base+17,3,[]⟩,⟨base+20,3,[(.read,s.regs.rdi,8)]⟩,
   ⟨base+23,5,[]⟩,⟨base+28,4,[]⟩,⟨base+32,2,[]⟩]

structure Tested (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base + (if count s ≤ 20 then 34 else 50)
  live : t.ms = none
  sp : t.regs.rsp = s.regs.rsp-88
  df : t.flags.df = false
  cid : t.regs.rbx = s.regs.rdi
  dst : t.regs.rbp = s.regs.rsi
  status : t.regs.rax = 2
  mem : t.mem = spills s 6

theorem test (e : Entry os base s) :
    ∃ t, Path base s (initLog base s) t ∧ Tested base s t := by
  let v := adjust s
  have pc : v.rip = base+14 := by
    change s.rip+10+4 = _
    rw [e.pc,BitVec.add_assoc];rfl
  have sp : v.regs.rsp = s.regs.rsp-88 := by
    change s.regs.rsp-48-40 = _
    rw [BitVec.sub_sub];rfl
  have f : Fixed s v.mem := Delta.refl
  have p14 := single14 (s:=v) (f.code e) pc e.running
  let z17 := op14 v
  have c17 : z17.rip = base+17 := by change v.rip+3 = _;rw [pc,BitVec.add_assoc];rfl
  have p17 := single17 (s:=z17) (f.code e) c17 e.running
  let z20 := op17 z17
  have c20 : z20.rip = base+20 := by change z17.rip+3 = _;rw [c17,BitVec.add_assoc];rfl
  have p20 := single20 (s:=z20) (f.code e) c20 e.running
  have addr : z20.regs.rbx = s.regs.rdi := rfl
  rw [addr] at p20
  have len : z20.mem.readSize .q z20.regs.rbx = s.mem.readSize .q s.regs.rdi := by
    rw [addr]
    apply read_word_unchanged
    intro j hj
    exact f.same e (e.buffers.cid.away (show j < 32 by omega))
  let z23 := op20 z20
  have c23 : z23.rip = base+23 := by change z20.rip+3 = _;rw [c20,BitVec.add_assoc];rfl
  have p23 := single23 (s:=z23) (f.code e) c23 e.running
  let z28 := op23 z23
  have c28 : z28.rip = base+28 := by change z23.rip+5 = _;rw [c23,BitVec.add_assoc];rfl
  have p28 := single28 (s:=z28) (f.code e) c28 e.running
  let z32 := op28 z28
  have c32 : z32.rip = base+32 := by change z28.rip+4 = _;rw [c28,BitVec.add_assoc];rfl
  have p32 := single32 (s:=z32) (f.code e) c32 e.running
  have cond : Cc.a.eval z32.flags = decide (20 < count s) := by
    change Cc.a.eval (Flags.sub .q (z20.mem.readSize .q z20.regs.rbx) 20 z28.flags) = _
    rw [len,unsignedHi];rfl
  have df : z32.flags.df = false := e.forward
  refine ⟨_,(prefixPath e).trans (p14.trans (p17.trans (p20.trans (p23.trans (p28.trans p32))))),?_⟩
  unfold op32
  rw [cond,c32]
  by_cases ok : count s ≤ 20
  · rw [if_neg (by simp [ok])]
    exact ⟨by rw [if_pos ok]; exact (BitVec.add_assoc _ _ _),e.running,sp,df,rfl,rfl,rfl,rfl⟩
  · have can : canonical (base+50) = true := e.codeValid 50 (by decide)
    rw [if_pos (by simp;omega),show base+32+2#64+16 = base+50 by bv_omega]
    simp only [Cpu.setRipChecked,can,if_true]
    exact ⟨by rw [if_neg ok],e.running,sp,df,rfl,rfl,rfl,rfl⟩

#print axioms test
end Quic.InitialKeys.X86_64
