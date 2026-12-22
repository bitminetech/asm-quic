import Proofs.QuicOnFinX86Bytes

namespace Quic.OnFin.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.OnFin.Registered
open Quic.HkdfExtract (atByte within inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}


theorem equalFlag (a b : Val) (f : Flags) :
    Cc.e.eval (Flags.sub .q a b f) = decide (a = b) := by
  apply Bool.eq_iff_iff.mpr
  simp [Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,allOnes]
  <;> bv_omega

theorem differentFlag (a b : Val) (f : Flags) :
    Cc.ne.eval (Flags.sub .q a b f) = decide (a ≠ b) := by
  change (!Cc.e.eval (Flags.sub .q a b f)) = _
  rw [equalFlag];simp

theorem lessFlag (a b : Val) (f : Flags) :
    Cc.b.eval (Flags.sub .q a b f) = decide (¬b.toNat ≤ a.toNat) := by
  simp [Flags.sub,Flags.subCF,Flags.fromResult,Value.uval,Cc.eval]


def testLog (base sp : Val) := (saveLog base sp 6 ++ [⟨base+10,4,[]⟩]) ++
  [⟨base+14,3,[]⟩,⟨base+17,3,[]⟩,⟨base+20,3,[]⟩,⟨base+23,4,[]⟩,⟨base+27,6,[]⟩]

def tested (base : Val) (s : Cpu) (off : Val) : Cpu :=
  {op23 (op20 (op17 (op14 (adjust s)))) with rip := base+off}

theorem test (e : Entry os base s) :
    Path base s (testLog base s.regs.rsp)
      (tested base s (if length (pointers base s) = 32 then 33 else 197)) := by
  let t14 := adjust s
  have pc14 : t14.rip = base+14 := by
    change s.rip+10+4 = _
    rw [e.pc,BitVec.add_assoc];rfl
  have code := prologueImage e 6 (by decide)
  have p14 := single14 (s:=t14) code pc14 e.running
  let t17 := op14 t14
  have pc17 : t17.rip = base+17 := by
    change t14.rip+3 = _
    rw [pc14,BitVec.add_assoc];rfl
  have p17 := single17 (s:=t17) code pc17 e.running
  let t20 := op17 t17
  have pc20 : t20.rip = base+20 := by
    change t17.rip+3 = _
    rw [pc17,BitVec.add_assoc];rfl
  have p20 := single20 (s:=t20) code pc20 e.running
  let t23 := op20 t20
  have pc23 : t23.rip = base+23 := by
    change t20.rip+3 = _
    rw [pc20,BitVec.add_assoc];rfl
  have p23 := single23 (s:=t23) code pc23 e.running
  let t27 := op23 t23
  have pc27 : t27.rip = base+27 := by
    change t23.rip+4 = _
    rw [pc23,BitVec.add_assoc];rfl
  have p27 := single27 (s:=t27) code pc27 e.running
  have flag : Cc.ne.eval t27.flags = decide (length (pointers base s) ≠ 32) := by
    change Cc.ne.eval (Flags.sub .q (s.regs.rsi-s.regs.rdi) 32 t23.flags) = _
    rw [differentFlag]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,ne_eq,length,pointers]
    exact not_congr (BitVec.toNat_inj (x:=s.regs.rsi-s.regs.rdi) (y:=32)).symm
  have fall : t27.rip+6#64 = base+33 := by rw [pc27,BitVec.add_assoc];rfl
  have skip : t27.rip+6#64+164 = base+197 := by rw [fall,BitVec.add_assoc];rfl
  have valid : canonical (base+197) = true := e.codeValid 197 (by decide)
  have same : op27 t27 = tested base s (if length (pointers base s) = 32 then 33 else 197) := by
    by_cases h : length (pointers base s) = 32
    · simp only [op27,flag,ne_eq,h,not_true,decide_false,Bool.false_eq_true,if_false,if_true,fall];rfl
    · simp only [op27,flag,decide_eq_true h,if_true,Cpu.setRipChecked,skip,valid,if_neg h];rfl
  rw [same] at p27
  exact (prefixPath e).trans (p14.trans (p17.trans (p20.trans (p23.trans p27))))

def rejectLog (base sp : Val) : List Event :=
  testLog base sp ++ [⟨base+197,5,[]⟩] ++ popLog base sp

theorem reject (e : Entry os base s) (bad : length (pointers base s) ≠ 32) :
    ∃ v, Path base s (rejectLog base s.regs.rsp) v ∧ v.ms = none ∧
      v.rip = returnPC s ∧ v.regs.rsp = s.regs.rsp + 8 ∧
      v.regs.rax = status (pointers base s) (count s) s.mem.read ∧
      nonvolatile v = nonvolatile s ∧ v.flags.df = false ∧
      Quic.FinishedMac.Outside (bottom s) 2000 s.mem.read v.mem.read := by
  have path := test e
  rw [if_neg bad] at path
  let t := tested base s 197
  have r := single197 (s:=t) (prologueImage e 6 (by decide)) rfl e.running
  have back : Back base s (op197 t) := by
    refine ⟨?_,e.running,?_,fun _ _ => rfl⟩
    · change base+197+5 = _
      rw [BitVec.add_assoc];rfl
    · change s.regs.rsp-48-120 = _
      rw [BitVec.sub_sub];rfl
  obtain ⟨v,last,mem,sp,pc,live,nv,rax,df⟩ := restorePath e back
  refine ⟨v,(path.trans r).trans last,live,pc,sp,?_,nv,df.trans e.forward,?_⟩
  · rw [badLength _ _ _ bad,rax];rfl
  · intro a ha
    rw [mem]
    apply prologueAway e 6 (by decide)
    rw [within,e.low] at ha
    unfold outside
    omega

end Quic.OnFin.X86_64
