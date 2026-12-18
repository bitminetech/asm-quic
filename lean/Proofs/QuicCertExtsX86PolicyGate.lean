import Proofs.QuicCertExtsX86Consult

namespace Quic.CertExts.X86_64

open X86
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}



variable {d : Target} {i start : Nat} {critical : Bool}
variable {x y z : UInt8}

def statusPolicyLog (b : Buffers) : List Event :=
  [⟨b.entry + 821,3,[]⟩,
   ⟨b.entry + 824,2,[]⟩]

theorem statusPolicyScope (e : Loaded load a) :
    Scoped os.profile a.b (statusPolicyLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 821) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 824) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem statusPolicy (e : Loaded load a) (c : ForPolicy a s 821 d i)
    (status : s.regs.rax = 0) :
    ∃ t, Runs a (statusPolicyLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧ ForPolicy a t 826 d i := by
  have h := c.ready.active
  have p := h.atPC
  let u196 := op4885c0 s
  have r195 := site195 e p
  have p196 : At a u196 824 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site196 e p196
  have flag : Cc.ne.eval u196.flags = false := by
    change (!Cc.e.eval (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)) = _
    rw [testZero,status];rfl
  unfold op7526 at q
  rw [flag,if_neg (by decide)] at q
  let u := {u196 with rip := u196.rip+2}
  have pc : u.rip = a.b.entry + 826 := by
    change u196.rip + 2 = _
    rw [p196.pc,BitVec.add_assoc];rfl
  have r196 : Runs a [⟨u196.rip,2,[]⟩] u196 u := q
  have path := r195.append r196
  simp only [observe,p.pc,p196.pc,List.cons_append,List.nil_append] at path
  have live : Live a u 826 := ⟨⟨pc,p.live,p.frame⟩,h.stack,h.bank,h.ambient,h.out⟩
  exact ⟨u,path,rfl,⟨live,c.ready.base,c.ready.pos,c.ready.stop,c.ready.table⟩,c.limit⟩

def answerPolicyLog (b : Buffers) (os : OS) : List Event :=
  [⟨b.entry + 826,6,[(.read,b.slot os.profile 80,8)]⟩,
   ⟨b.entry + 832,2,[]⟩]

theorem answerPolicyScope (e : Loaded load a) :
    Scoped os.profile a.b (answerPolicyLog a.b os) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 826) (w := 6) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.slot os.profile 80,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
  refine Scoped.cons (g.observed (d := 832) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem answerPolicy (e : Loaded load a) (c : ForPolicy a s 826 d i)
    {v : Address} (ans : wordAt (bytes s.mem) (a.b.slot os.profile 80) = v) :
    ∃ t, Runs a (answerPolicyLog a.b os) s t ∧ bytes t.mem = bytes s.mem ∧
      ForPolicy a t (if v = 0 then 864 else 834) d i := by
  have h := c.ready.active
  have g := e.geometry
  have slot := (g.slotInside (off := 80) (n := 8) (by decide) (by decide)).2
  have fit := subvalid g.stack slot
  have p := h.atPC
  have ptr : s.regs.rsp+112 = a.b.slot os.profile 80 := by
    rw [h.stack];exact slotAt a.b os 80
  let u198 := op48837c247000 s
  have r197 := site197 e p
  have p198 : At a u198 832 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 6 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site198 e p198
  have flag : Cc.e.eval u198.flags = decide (v = 0) := by
    unfold u198 op48837c247000
    dsimp only
    rw [sameWord,ptr,read_word _ _ fit,ans];simp
  let dest := a.b.entry + BitVec.ofNat 64 (if v = 0 then 864 else 834)
  let u := {u198 with rip := dest}
  have jump : op741e u198 = u := by
    unfold op741e u dest
    rw [flag,p198.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 832#64 + 2 + 30 = a.b.entry + BitVec.ofNat 64 864 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 864 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r197.append (q)
  simp only [observe,p.pc,p198.pc,List.cons_append,List.nil_append] at path
  simp only [Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,ptr] at path
  have live : Live a u (if v = 0 then 864 else 834) := ⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.ambient,h.out⟩
  exact ⟨u,path,rfl,⟨live,c.ready.base,c.ready.pos,c.ready.stop,c.ready.table⟩,c.limit⟩

end Quic.CertExts.X86_64
