import Proofs.QuicMaybeKeyUpdateX86Ops
import Proofs.QuicNextRxKeysX86Resident
import Proofs.QuicMaybeKeyUpdateFinish

namespace Quic.MaybeKeyUpdate.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.MaybeKeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u : Cpu} {a : Val}

open Quic.NextRxKeys.X86_64 (wordRead)

structure Ready (base : Val) (s t : Cpu) (i : Nat) : Prop where
  pc : t.rip = offset base i
  live : t.ms = none
  forward : t.flags.df = false
  saved : nonvolatile t = nonvolatile s
  stack : t.regs.rsp = s.regs.rsp-8
  memory : t.mem = s.mem

variable {i : Nat}

theorem Ready.owner (h : Ready base s t i) : t.regs.rbx = s.regs.rbx := congrArg Prod.fst h.saved
theorem Ready.state (h : Ready base s t i) : t.regs.r15 = s.regs.r15 :=
  congrArg (fun p => p.2.2.2.2.2) h.saved
theorem Ready.image (h : Ready base s t i) (e : Start base s) :
    readsImage t.mem.read base x86Image := h.memory.symm ▸ e.code

theorem entryStep (e : Start base s) :
    Path base s [⟨base+0,4,[]⟩] (op0 s) ∧ Ready base s (op0 s) 4 := by
  refine ⟨single0 e.code (by rw [e.pc];exact (BitVec.add_zero base).symm) e.running,
    ⟨?_,e.running,e.forward,rfl,rfl,rfl⟩⟩
  change s.rip+4 = base+4
  rw [e.pc]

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

theorem testFlag (a : Val) (b : Bool) (f : Flags) :
    Cc.e.eval (Flags.logic .q a b f) = decide (a = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp [Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,allOnes]

theorem testNotFlag (a : Val) (b : Bool) (f : Flags) :
    Cc.ne.eval (Flags.logic .q a b f) = decide (a ≠ 0) := by
  change (!Cc.e.eval (Flags.logic .q a b f)) = _
  rw [testFlag];simp

theorem load31 (e : Start base s) (r : Ready base s t 31) :
    ∃ u, Path base t [⟨base+31,7,[(.read,s.regs.r15+200,8)]⟩] u ∧ Ready base s u 38 ∧
      u.regs.rcx = (control s).configured := by
  have pc : t.rip = base+31 := r.pc
  have p := single31 (r.image e) pc r.live
  rw [r.state] at p
  refine ⟨op31 t,p,⟨?_,r.live,r.forward,r.saved,r.stack,r.memory⟩,?_⟩
  · change t.rip+7 = base+38
    rw [pc,BitVec.add_assoc];rfl
  · change t.mem.readSize .q (t.regs.r15+200) = _
    rw [r.memory,r.state,wordRead];rfl

theorem load43 (e : Start base s) (r : Ready base s t 43) :
    ∃ u, Path base t [⟨base+43,5,[]⟩] u ∧ Ready base s u 48 ∧
      u.regs.rcx = 1000000 := by
  have pc : t.rip = base+43 := r.pc
  have p := single43 (r.image e) pc r.live
  refine ⟨op43 t,p,⟨?_,r.live,r.forward,r.saved,r.stack,r.memory⟩,rfl⟩
  · change t.rip+5 = base+48
    rw [pc,BitVec.add_assoc];rfl

theorem load57 (e : Start base s) (r : Ready base s t 57) :
    ∃ u, Path base t [⟨base+57,7,[(.read,s.regs.rbx+1352,8)]⟩] u ∧ Ready base s u 64 ∧
      u.regs.rax = (control s).largest := by
  have pc : t.rip = base+57 := r.pc
  have p := single57 (r.image e) pc r.live
  rw [r.owner] at p
  refine ⟨op57 t,p,⟨?_,r.live,r.forward,r.saved,r.stack,r.memory⟩,?_⟩
  · change t.rip+7 = base+64
    rw [pc,BitVec.add_assoc];rfl
  · change t.mem.readSize .q (t.regs.rbx+1352) = _
    rw [r.memory,r.owner,wordRead];rfl

end Quic.MaybeKeyUpdate.X86_64
