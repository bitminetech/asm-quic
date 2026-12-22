import Proofs.QuicInstallKeysX86Grants
namespace Quic.InstallKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InstallKeys.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u v : Cpu} {a : Val} {os : OS} {k : Direction} {done : List UInt8}


theorem different (a b : Val) (f : Flags) :
    Cc.ne.eval (Flags.sub .q a b f) = decide (a ≠ b) := by
  apply Bool.eq_iff_iff.mpr
  simp [Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,allOnes]
  bv_omega

theorem spaceEq (e : Entry base s) :
    s.regs.rbx + (Value.imulPair .q s.regs.rdi 496).1 + 344 = record (pointers base s) := by
  rw [address _ e.inputs.index]
  have lt : s.regs.rdi.toNat < 3 := e.inputs.index
  have v : s.regs.rdi = 0 ∨ s.regs.rdi = 1 ∨ s.regs.rdi = 2 := by bv_omega
  change _ = s.regs.rbx + s.regs.rdi * 496 + 344
  rcases v with v|v|v <;> rw [v] <;> rfl

structure Pending (base : Val) (s t : Cpu) : Prop extends Resident base s t [] where
  pc : t.rip = base+36
  sp : t.regs.rsp = s.regs.rsp-88
  conn : t.regs.rbx = s.regs.rbx
  space : t.regs.r12 = record (pointers base s)
  rx : t.regs.r13 = s.regs.rsi
  tx : t.mem.readSize .q (spillAddress s 11) = s.regs.rdx
  client : t.regs.rsi = s.regs.rsi
  server : t.regs.rdx = s.regs.rdx

def startLog (base sp : Val) : List Event :=
  [⟨base+10,4,[]⟩,⟨base+14,7,[]⟩,⟨base+21,8,[]⟩,⟨base+29,3,[]⟩,⟨base+32,4,[(.write,sp-88,8)]⟩]

theorem allocate (e : Entry base s) :
    ∃ t, Path base (afterPush .currentUnix s 6) (startLog base s.regs.rsp) t ∧ Pending base s t := by
  have r := start e
  have code := r.image e (by decide)
  let a := afterPush .currentUnix s 6
  have pc : a.rip = base+10 := by
    change s.rip+10 = _
    rw [e.pc]
  have path := single10 (s:=a) code pc r.live
  let b := op10 a
  have stack : b.regs.rsp = s.regs.rsp-88 := by
    change s.regs.rsp-48-40 = _
    rw [BitVec.sub_sub];rfl
  have loc : b.rip = base+14 := by
    change a.rip+4 = _
    rw [pc,BitVec.add_assoc];rfl
  have mul := single14 (s:=b) code loc r.live
  let c := op14 b
  have at21 : c.rip = base+21 := by
    change b.rip+7 = _
    rw [loc,BitVec.add_assoc];rfl
  have add := single21 (s:=c) code at21 r.live
  let d := op21 c
  have at29 : d.rip = base+29 := by
    change c.rip+8 = _
    rw [at21,BitVec.add_assoc];rfl
  have mv := single29 (s:=d) code at29 r.live
  let f := op29 d
  have at32 : f.rip = base+32 := by
    change d.rip+3 = _
    rw [at29,BitVec.add_assoc];rfl
  have store := single32 (s:=f) code at32 r.live
  have sp : f.regs.rsp = s.regs.rsp-88 := stack
  rw [sp] at store
  have mem : (op32 f).mem = a.mem.writeSize .q (spillAddress s 11) s.regs.rdx := by
    unfold op32
    rw [sp];rfl
  refine ⟨op32 f,path.trans (mul.trans (add.trans (mv.trans store))),
    r.store (j:=11) (by decide) (by decide) e _ (by decide) mem r.live r.df,
    ?_,stack,rfl,spaceEq (s:=s) e,rfl,?_,rfl,rfl⟩
  · change f.rip+4 = _
    rw [at32,BitVec.add_assoc];rfl
  · rw [mem,read_write_word]

theorem Pending.roleRead (h : Pending base s t) (e : Entry base s) :
    t.mem.readSize .q (t.regs.rbx+16) = role (pointers base s) s.mem.read := by
  rw [h.conn,wordRead]
  apply wordSame
  intro i hi
  apply h.progress.frame _ (e.inputs.role.away hi)
  unfold within
  simp

end Quic.InstallKeys.X86_64
