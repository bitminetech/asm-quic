import Proofs.QuicUnprotectX86Zone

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


theorem below (x y : Val) (f : Flags) :
    Cc.b.eval (Flags.sub .q x y f) = decide (x.toNat < y.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [Flags.sub,Flags.subCF,Value.uval,Flags.subResult,Flags.fromResult,Value.trunc,Size.mask,Cc.eval,allOnes]
  <;> bv_omega

theorem above (x y : Val) (f : Flags) :
    Cc.a.eval (Flags.sub .q x y f) = decide (y.toNat < x.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [Flags.sub,Flags.subCF,Value.uval,Flags.subResult,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,allOnes]
  <;> bv_omega

structure Tested (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base+43
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = s.regs.rsp-104
  key : t.regs.rbx = s.regs.rdi
  buf : t.regs.rbp = s.regs.rsi
  pn : t.regs.r12 = s.regs.rdx
  len : t.regs.r13 = s.regs.rcx
  room : t.regs.rcx = s.regs.rcx-20
  work : t.mem.readSize .q (spot s 1632) = s.regs.r8
  status : t.regs.rax = 3
  short : Cc.b.eval t.flags = decide (s.regs.rcx.toNat < 20)
  fixed : Fixed s t.mem

def testLog (base : Val) (s : Cpu) :=
  (saveLog base s.regs.rsp 6 ++ [⟨base+10,4,[]⟩]) ++
  [⟨base+14,3,[]⟩,
   ⟨base+17,3,[]⟩,
   ⟨base+20,3,[]⟩,
   ⟨base+23,3,[]⟩,
   ⟨base+26,5,[(.write,spot s 1632,8)]⟩,
   ⟨base+31,5,[]⟩,
   ⟨base+36,3,[]⟩,
   ⟨base+39,4,[]⟩]

theorem testPath (e : Entry os base s) :
    ∃ t, Path base s (testLog base s) t ∧ Tested base s t := by
  let v14 := adjust s
  have c14 : v14.rip = base+14 := by
    change s.rip+10+4 = _
    rw [e.pc,BitVec.add_assoc];rfl
  have sp : v14.regs.rsp = s.regs.rsp-104 := by
    change s.regs.rsp-48-56 = _
    bv_omega
  have f : Fixed s v14.mem := Delta.refl
  have p14 := single14 (s:=v14) (f.code e) c14 e.running
  let v17 := op14 v14
  have c17 : v17.rip = base+17 := by
    change v14.rip+3 = _
    rw [c14,BitVec.add_assoc];rfl
  have p17 := single17 (s:=v17) (f.code e) c17 e.running
  let v20 := op17 v17
  have c20 : v20.rip = base+20 := by
    change v17.rip+3 = _
    rw [c17,BitVec.add_assoc];rfl
  have p20 := single20 (s:=v20) (f.code e) c20 e.running
  let v23 := op20 v20
  have c23 : v23.rip = base+23 := by
    change v20.rip+3 = _
    rw [c20,BitVec.add_assoc];rfl
  have p23 := single23 (s:=v23) (f.code e) c23 e.running
  let v26 := op23 v23
  have c26 : v26.rip = base+26 := by
    change v23.rip+3 = _
    rw [c23,BitVec.add_assoc];rfl
  have p26 := single26 (s:=v26) (f.code e) c26 e.running
  let v31 := op26 v26
  have c31 : v31.rip = base+31 := by
    change v26.rip+5 = _
    rw [c26,BitVec.add_assoc];rfl
  have addr : v26.regs.rsp+8 = spot s 1632 := by
    change v14.regs.rsp+8 = _
    rw [sp];unfold spot bottom atByte;bv_omega
  rw [addr] at p26
  have mem : v31.mem = v14.mem.writeSize .q (spot s 1632) s.regs.r8 :=
    congrArg (fun a => v14.mem.writeSize .q a s.regs.r8) addr
  have g : Fixed s v31.mem := by rw [mem]; exact f.write e _ (by decide)
  have p31 := single31 (s:=v31) (g.code e) c31 e.running
  let v36 := op31 v31
  have c36 : v36.rip = base+36 := by
    change v31.rip+5 = _
    rw [c31,BitVec.add_assoc];rfl
  have p36 := single36 (s:=v36) (g.code e) c36 e.running
  let v39 := op36 v36
  have c39 : v39.rip = base+39 := by
    change v36.rip+3 = _
    rw [c36,BitVec.add_assoc];rfl
  have p39 := single39 (s:=v39) (g.code e) c39 e.running
  let v43 := op39 v39
  have c43 : v43.rip = base+43 := by
    change v39.rip+4 = _
    rw [c39,BitVec.add_assoc];rfl
  refine ⟨v43,(prefixPath e).trans (p14.trans (p17.trans (p20.trans (p23.trans (p26.trans (p31.trans (p36.trans p39))))))),c43,e.running,
    e.forward,sp,rfl,rfl,rfl,rfl,rfl,?_,rfl,?_,g⟩
  · change v31.mem.readSize .q _ = _
    rw [mem,read_write_word]
  · exact below s.regs.rcx 20 v39.flags

end Quic.Unprotect.X86_64
