import Proofs.QuicInitialInstallX86Zone
import Expected.QuicInitialKeysX86Child

namespace Quic.InitialInstall.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialInstall.Registered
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


def launchLog (base : Val) (s : Cpu) :=
  (saveLog base s.regs.rsp 6 ++ [⟨base+10,7,[]⟩]) ++
  [⟨base+17,3,[]⟩,⟨base+20,5,[]⟩,⟨base+25,5,[(.write,spot s 1936-8,8)]⟩]

structure Issued (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = childPC base
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = spot s 1928
  dst : t.regs.rdi = spot s 1968
  cid : t.regs.rsi = s.regs.rdi
  conn : t.regs.rbx = s.regs.rbx
  ret : Quic.InitialDerive.X86_64.returnPC t = base+30
  fixed : Fixed s t.mem

theorem launch (e : Entry os base s) (can : canonical (childPC base) = true) :
    ∃ t, Path base s (launchLog base s) t ∧ Issued base s t := by
  let v := adjust s
  have pc : v.rip = base+17 := by
    change s.rip+10+7 = _
    rw [e.pc,BitVec.add_assoc];rfl
  have sp : v.regs.rsp = spot s 1936 := by
    change s.regs.rsp-48-152 = _
    unfold spot bottom atByte;bv_omega
  have f : Fixed s v.mem := Delta.refl
  have p17 := single17 (s:=v) (f.code e) pc e.running
  let t := op17 v
  have c20 : t.rip = base+20 := by change v.rip+3 = _;rw [pc,BitVec.add_assoc];rfl
  have p20 := single20 (s:=t) (f.code e) c20 e.running
  let w := op20 t
  have c25 : w.rip = base+25 := by change t.rip+5 = _;rw [c20,BitVec.add_assoc];rfl
  have p25 := call25 (t:=w) (os:=os) (f.code e) c25 e.running sp can
  refine ⟨_,(prefixPath e).trans (p17.trans (p20.trans p25)),
    rfl,e.running,e.forward,rfl,?_,rfl,rfl,read_write_word _ _ _,f.write e _ (by decide)⟩
  change v.regs.rsp+32 = _
  rw [sp];exact plus _ 1936 32

#print axioms launch
end Quic.InitialInstall.X86_64
