import Proofs.QuicCertExtsX86Pending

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



open EthLib.Serialization

variable {d : Target} {i tag first last : Nat} {critical : Bool}

def noncriticalLog (b : Buffers) : List Event :=
  [⟨b.entry + 470,9,[(.write,localAt b 16,8)]⟩]

theorem noncriticalScope (e : Loaded load a) :
    Scoped os.profile a.b (noncriticalLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 470) (w := 9) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,localAt a.b 16,8) from .inr (localCell g (by decide)).1))) ?_
  exact Scoped.empty

theorem noncritical (e : Loaded load a) (c : Lookup a s 470 d) :
    ∃ t, Runs a (noncriticalLog a.b) s t ∧ Work os.profile a.b (bytes s.mem) (bytes t.mem) ∧
      Pending a t (prepOffset .field 0) d (d.pos+d.width) false := by
  have m := c.key.measured
  have b := m.ready
  have h := b.active
  have p := h.atPC
  let u116 := op48c744241000000000 s
  have r115 := site115 e p
  have ptr : s.regs.rsp+16 = localAt a.b 16 := by rw [h.stack];rfl
  obtain ⟨fr,bank,work,value,rest⟩ := putLocal e (d := 16) (v := 0)
    (t := u116) (by decide) p.frame h.bank (by unfold u116 op48c744241000000000;rw [ptr])
  have firstSlot := (rest 0 (by decide) (by decide)).trans m.first
  have widthSlot := (rest 8 (by decide) (by decide)).trans m.widthWord
  have packedSlot := (rest 24 (by decide) (by decide)).trans c.key.packedWord
  have p116 : At a u116 479 := by
    refine ⟨?_,p.live,fr⟩
    change s.rip + 9 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r115
  simp only [observe,p.pc] at run
  simp only [Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,ptr] at run
  have live : Live a u116 479 := ⟨p116,h.stack,bank,h.ambient,h.out⟩
  exact ⟨u116,run,work,
    ⟨live,b.base,b.pos,b.stop,b.table⟩,m.limit,
    firstSlot,widthSlot,packedSlot,value⟩

def criticalFlagLog (b : Buffers) : List Event :=
  [⟨b.entry + 576,9,[(.write,localAt b 16,8)]⟩,
   ⟨b.entry + 585,3,[]⟩]

theorem criticalFlagScope (e : Loaded load a) :
    Scoped os.profile a.b (criticalFlagLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 576) (w := 9) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,localAt a.b 16,8) from .inr (localCell g (by decide)).1))) ?_
  refine Scoped.cons (g.observed (d := 585) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem criticalFlag (e : Loaded load a) (c : Pending a s 576 d i false) (vals : Values s tag first last) :
    ∃ t, Runs a (criticalFlagLog a.b) s t ∧ Work os.profile a.b (bytes s.mem) (bytes t.mem) ∧
      Pending a t (prepOffset .octets 0) d (last) true := by
  have m := c
  have b := m.ready
  have h := b.active
  have p := h.atPC
  let u140 := op48c744241001000000 s
  have r139 := site139 e p
  have ptr : s.regs.rsp+16 = localAt a.b 16 := by rw [h.stack];rfl
  obtain ⟨fr,bank,work,value,rest⟩ := putLocal e (d := 16) (v := 1)
    (t := u140) (by decide) p.frame h.bank (by unfold u140 op48c744241001000000;rw [ptr])
  have firstSlot := (rest 0 (by decide) (by decide)).trans m.first
  have widthSlot := (rest 8 (by decide) (by decide)).trans m.widthWord
  have packedSlot := (rest 24 (by decide) (by decide)).trans c.packedWord
  have p140 : At a u140 585 := by
    refine ⟨?_,p.live,fr⟩
    change s.rip + 9 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u141 := op4c89cd u140
  have r140 := site140 e p140
  have p141 : At a u141 588 := by
    refine ⟨?_,p140.live,p140.frame⟩
    change u140.rip + 3 = _
    rw [p140.pc,BitVec.add_assoc]
    rfl
  have run := r139.append (r140)
  simp only [observe,p.pc,p140.pc,List.cons_append,List.nil_append] at run
  simp only [Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,ptr] at run
  have live : Live a u141 588 := ⟨p141,h.stack,bank,h.ambient,h.out⟩
  exact ⟨u141,run,work,
    ⟨live,b.base,vals.lastWord,b.stop,b.table⟩,m.limit,
    firstSlot,widthSlot,packedSlot,value⟩

end Quic.CertExts.X86_64
