import Proofs.QuicCertExtsX86Again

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

structure Relative (a : Invocation os) (s : Cpu) (d : Target) (i : Nat) (r : Result) : Prop where
  ready : Ready a s 741 i (d.count+1)
  limit : s.regs.r13 = BitVec.ofNat 64 d.stop
  first : s.regs.r8 = lo r
  last : s.regs.r9 = hi r

def relativeLog (b : Buffers) (os : OS) : List Event :=
  [⟨b.entry + 731,5,[(.read,b.slot os.profile 40,8)]⟩,
   ⟨b.entry + 736,5,[(.read,b.slot os.profile 40,8)]⟩]

theorem relativeScope (e : Loaded load a) :
    Scoped os.profile a.b (relativeLog a.b os) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 731) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.slot os.profile 40,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
  refine Scoped.cons (g.observed (d := 736) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.slot os.profile 40,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
  exact Scoped.empty

theorem relative (e : Loaded load a) (c : Posted a s 731 d i start critical)
    (startLe : a.b.start ≤ start) (stopLe : a.b.start ≤ d.stop)
    (base : wordAt (bytes s.mem) (a.b.slot os.profile 40) = BitVec.ofNat 64 a.b.start) :
    ∃ t, Runs a (relativeLog a.b os) s t ∧ bytes t.mem = bytes s.mem ∧
      Relative a t d i ⟨true,start-a.b.start,d.stop-a.b.start⟩ := by
  have b := c.ready
  have h := b.active
  have g := e.geometry
  have cell := (g.slotInside (off := 40) (n := 8) (by decide) (by decide)).2
  have p := h.atPC
  have ptr : s.regs.rsp+72 = a.b.slot os.profile 40 := by rw [h.stack];exact slotAt a.b os 40
  have read : s.mem.readSize .q (a.b.slot os.profile 40) = BitVec.ofNat 64 a.b.start :=
    (read_word _ _ (subvalid g.stack cell)).trans base
  let u175 := op4c2b442448 s
  have r174 := site174 e p
  have p175 : At a u175 736 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u176 := op4c2b4c2448 u175
  have r175 := site175 e p175
  have p176 : At a u176 741 := by
    refine ⟨?_,p175.live,p175.frame⟩
    change u175.rip + 5 = _
    rw [p175.pc,BitVec.add_assoc]
    rfl
  have run := r174.append (r175)
  simp only [observe,p.pc,p175.pc,List.cons_append,List.nil_append] at run
  have ptr1 : u175.regs.rsp+72 = a.b.slot os.profile 40 := ptr
  simp only [Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,ptr,ptr1] at run
  have live : Live a u176 741 := ⟨p176,h.stack,h.bank,h.ambient,h.out⟩
  refine ⟨u176,run,rfl,⟨live,b.base,b.pos,b.stop,b.table⟩,c.limit,?_,?_⟩
  · change s.regs.r8 - s.mem.readSize .q (s.regs.rsp+72) = _
    rw [ptr,read,c.lo];exact subtractStart startLe
  · change s.regs.r9 - s.mem.readSize .q (s.regs.rsp+72) = _
    rw [ptr,read,c.hi];exact subtractStart stopLe

end Quic.CertExts.X86_64
