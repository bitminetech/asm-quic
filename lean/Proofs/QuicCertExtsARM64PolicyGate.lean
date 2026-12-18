import Proofs.QuicCertExtsARM64Consult

namespace Quic.CertExts.ARM64

open Arm64
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}



variable {d : Target} {i start : Nat} {critical : Bool}
variable {x y z : UInt8}

def statusPolicyLog (b : Buffers) : List Event :=
  [⟨b.entry + 692,4,[]⟩]

theorem statusPolicyScope (e : Loaded load a) :
    Scoped os.profile a.b (statusPolicyLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 692) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem statusPolicy (e : Loaded load a) (c : ForPolicy a s 692 d i)
    (status : reg s 0 = 0) :
    ∃ t, Runs a (statusPolicyLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧ ForPolicy a t 696 d i := by
  have h := c.ready.active
  have p := h.atPC
  have path := site173 e p
  unfold opb5000120 at path
  rw [status] at path
  let u := {s with pc := s.pc+4}
  have pc : u.pc = a.b.entry + 696 := by
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc];rfl
  have live : Live a u 696 := ⟨⟨pc,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  exact ⟨u,path,rfl,⟨live,c.ready.base,c.ready.pos,c.ready.stop,c.ready.table⟩,c.limit⟩

def answerPolicyLog (b : Buffers) (os : OS) : List Event :=
  [⟨b.entry + 696,4,[(.read,b.slot os.profile 80,8)]⟩,
   ⟨b.entry + 700,4,[]⟩]

theorem answerPolicyScope (e : Loaded load a) :
    Scoped os.profile a.b (answerPolicyLog a.b os) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 696) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.slot os.profile 80,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
  refine Scoped.cons (g.observed (d := 700) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem answerPolicy (e : Loaded load a) (c : ForPolicy a s 696 d i)
    {v : Address} (ans : wordAt (bytes s.mem) (a.b.slot os.profile 80) = v) :
    ∃ t, Runs a (answerPolicyLog a.b os) s t ∧ bytes t.mem = bytes s.mem ∧
      ForPolicy a t (if v = 0 then 728 else 704) d i := by
  have h := c.ready.active
  have g := e.geometry
  have slot := (g.slotInside (off := 80) (n := 8) (by decide) (by decide)).2
  have fit := subvalid g.stack slot
  have p := h.atPC
  have ptr : s.sp+80 = a.b.slot os.profile 80 := by
    rw [h.stack];exact slotAt a.b os 80
  let u175 := opf9402be9 s
  have r174 := site174 e p (aligned_sp e h.stack)
    (by rw [ptr];exact Framed.read e p.frame _ _ (.inr (.inr slot)))
  have p175 : At a u175 700 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site175 e p175
  have flag : (reg u175 9 == 0#64) = decide (v = 0) := by
    change (s.mem.read64 (s.sp+80) == 0#64) = _
    rw [ptr,read_word _ _ fit,ans];by_cases hv : v = 0#64 <;> simp [hv]
  let dest := a.b.entry + BitVec.ofNat 64 (if v = 0 then 728 else 704)
  let u := {u175 with pc := dest}
  have jump : opb40000e9 u175 = u := by
    unfold opb40000e9 u dest
    rw [flag,p175.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r174.append (q)
  simp only [observe,ptr] at path
  have live : Live a u (if v = 0 then 728 else 704) := ⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  exact ⟨u,path,rfl,⟨live,c.ready.base,c.ready.pos,c.ready.stop,c.ready.table⟩,c.limit⟩

end Quic.CertExts.ARM64
