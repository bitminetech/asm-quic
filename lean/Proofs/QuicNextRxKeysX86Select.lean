import Proofs.QuicNextRxKeysX86Second
namespace Quic.NextRxKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.NextRxKeys.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u v : Cpu} {a : Val} {os : OS}


theorem different (a b : Val) (f : Flags) :
    Cc.ne.eval (Flags.sub .q a b f) = decide (a ≠ b) := by
  apply Bool.eq_iff_iff.mpr
  simp [Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,allOnes]
  bv_omega

structure Selected (base : Val) (s t : Cpu) : Prop extends Resident base s t where
  pc : t.rip = base+32
  sp : t.regs.rsp = s.regs.rsp-168
  peer : t.regs.rdi = source (pointers base s) s.mem.read

def selectLog (base conn r : Val) : List Event :=
  [⟨base+10,4,[]⟩,⟨base+14,7,[]⟩,⟨base+21,5,[(.read,conn+16,8)]⟩,⟨base+26,2,[]⟩] ++
    if r = 0 then [⟨base+28,4,[]⟩] else []

theorem selectPath (e : Entry base s) :
    ∃ u, Path base (afterPush .currentUnix s 6)
      (selectLog base s.regs.rbx (role (pointers base s) s.mem.read)) u ∧ Selected base s u := by
  have r := start e
  have code := r.image e
  let a := afterPush .currentUnix s 6
  have pc : a.rip = base+10 := by
    change s.rip+10 = _
    rw [e.pc]
  have path := single10 (s:=a) code pc r.live
  let b := op10 a
  have stack : b.regs.rsp = s.regs.rsp-168 := by
    change s.regs.rsp-48-120 = _
    rw [BitVec.sub_sub];rfl
  have loc : b.rip = base+14 := by
    change a.rip+4 = _
    rw [pc,BitVec.add_assoc];rfl
  have lea := single14 (s:=b) code loc r.live
  let c := op14 b
  have at21 : c.rip = base+21 := by
    change b.rip+7 = _
    rw [loc,BitVec.add_assoc];rfl
  have test := single21 (s:=c) code at21 r.live
  let d := op21 c
  have pc26 : d.rip = base+26 := by
    change c.rip+5 = _
    rw [at21,BitVec.add_assoc];rfl
  have jump := single26 (s:=d) code pc26 r.live
  have span : Quic.ExpandLabel.Span (bottom s) 1712 (s.regs.rbx+16) 8 :=
    Quic.DeriveKeys.slice (i:=16) e.inputs.connection (by decide) (by decide) (by decide)
  have read : c.mem.readSize .q (c.regs.rbx+16) = s.mem.readSize .q (s.regs.rbx+16) :=
    read_word_unchanged (s.regs.rbx+16) (fun i hi => r.frame _ (span.away hi))
  have branch : Cc.ne.eval d.flags = decide (role (pointers base s) s.mem.read ≠ 0) := by
    unfold d op21
    rw [different,read,wordRead]
    rfl
  unfold selectLog
  by_cases z : role (pointers base s) s.mem.read = 0
  · rw [if_pos z]
    let f := {d with rip := d.rip+2}
    have eq : op26 d = f := by simp [op26,branch,z,f]
    rw [eq] at jump
    have at28 : f.rip = base+28 := by
      change d.rip+2 = _
      rw [pc26,BitVec.add_assoc];rfl
    have mv := single28 (s:=f) code at28 r.live
    refine ⟨op28 f,path.trans (lea.trans (test.trans (jump.trans mv))),
      ⟨r.live,r.df,r.stack,r.owner,r.frame⟩,?_,stack,?_⟩
    · change f.rip+4 = _
      rw [at28,BitVec.add_assoc];rfl
    · change s.regs.rbx+1832+32 = _
      rw [source,if_pos z,BitVec.add_assoc];rfl
  · rw [if_neg z]
    let f := {d with rip := base+32}
    have eq : op26 d = f := by
      have valid : canonical (base+32) = true := e.codeValid 32 (by decide)
      have target : d.rip+2+4 = base+32 := by rw [pc26,BitVec.add_assoc,BitVec.add_assoc];rfl
      simp only [op26,branch,decide_eq_true z,if_true,Cpu.setRipChecked,target,valid];rfl
    rw [eq] at jump
    refine ⟨f,path.trans (lea.trans (test.trans jump)),⟨r.live,r.df,r.stack,r.owner,r.frame⟩,rfl,stack,?_⟩
    rw [source,if_neg z];rfl

end Quic.NextRxKeys.X86_64
