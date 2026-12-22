import Proofs.QuicKeyUpdateX86Resident
namespace Quic.KeyUpdate.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.KeyUpdate.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u v : Cpu} {a : Val} {os : OS}

variable {x y : Cpu} {d : Side} {ra : Nat}

theorem samePointers (pub : Public s x) (base : Val) : pointers base s = pointers base x := by
  obtain ⟨sp,c,_,_⟩ := pub
  simp only [pointers,c,work,inner,sp]

structure Prepared (base : Val) (s t : Cpu) (ra : Nat) : Prop extends Resident base s t where
  sp : t.regs.rsp = spillAddress s 18
  ret : returnPC t = offset base ra
  inside : ra < 444

theorem Prepared.available (r : Prepared base s t ra) (e : Entry base s) : Available base s t :=
  ⟨fun a f w => r.frame a ((off e).mp f) w,r.sp,r.owner⟩

theorem Prepared.room (r : Prepared base s t ra) (e : Entry base s) :
    t.regs.rsp.toNat = s.regs.rsp.toNat-144 := by rw [r.sp];exact slotNat e (by decide)

theorem Prepared.stackBounds (r : Prepared base s t ra) (e : Entry base s)
    {n : Nat} (fit : n ≤ 1704) : n ≤ t.regs.rsp.toNat ∧ t.regs.rsp.toNat + 8 ≤ 2^64 ∧
    t.regs.rsp.toNat % 16 = 8 ∧
    ∀ a, ¬outside a (t.regs.rsp.toNat-n) (n+8) → canonical a = true := by
  have := e.stackLower
  have := e.stackUpper
  have := e.stackAlign
  rw [r.room e]
  refine ⟨by omega,by omega,by omega,?_⟩
  intro a f
  apply e.stackValid
  unfold stackFree outside
  unfold outside at f
  omega

theorem Prepared.valid (r : Prepared base s t ra) (e : Entry base s) :
    canonical (returnPC t) = true := by rw [r.ret];exact e.codeValid ra r.inside

theorem Prepared.public (r : Prepared base s t ra) (q : Prepared base x y ra)
    (pub : Public s x) : t.regs.rsp = y.regs.rsp ∧ returnPC t = returnPC y :=
  ⟨by rw [r.sp,q.sp,spillAddress,spillAddress,pub.1],r.ret.trans q.ret.symm⟩

def Resumed (base : Val) (s u : Cpu) (ra : Nat) :=
  Resident base s u ∧ u.rip = offset base ra ∧ u.regs.rsp = s.regs.rsp-136

theorem Prepared.resume (r : Prepared base s t ra) (e : Entry base s)
    (live : u.ms = none) (pc : u.rip = returnPC t) (sp : u.regs.rsp = t.regs.rsp+8)
    (regs : nonvolatile u = nonvolatile t) (forward : u.flags.df = false)
    (stable : ∀ a, high s a → ¬writable (pointers base s) a → u.mem.read a = t.mem.read a) :
    Resumed base s u ra := by
  obtain ⟨saved,frame⟩ := r.advance e stable
  have owner : u.regs.rbx = t.regs.rbx := congrArg Prod.fst regs
  refine ⟨⟨live,forward,saved,owner.trans r.owner,frame⟩,pc.trans r.ret,?_⟩
  rw [sp,r.sp]
  change s.regs.rsp-144+8 = _
  bv_omega

theorem highAway (e : Entry base s) {n : Nat} (fit : n ≤ 1704)
    (f : high s a) : ¬within (low s n) (n+8) a := by
  have := e.stackLower
  unfold within
  rw [lower e fit]
  unfold high at f
  omega

end Quic.KeyUpdate.X86_64
