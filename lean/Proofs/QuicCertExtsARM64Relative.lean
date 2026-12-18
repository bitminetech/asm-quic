import Proofs.QuicCertExtsARM64Again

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

structure Relative (a : Invocation os) (s : State) (d : Target) (i : Nat) (r : Result) : Prop where
  ready : Ready a s 624 i (d.count+1)
  limit : reg s 22 = BitVec.ofNat 64 d.stop
  first : reg s 4 = lo r
  last : reg s 5 = hi r

def relativeLog (b : Buffers) (os : OS) : List Event :=
  [⟨b.entry + 612,4,[(.read,b.slot os.profile 40,8)]⟩,
   ⟨b.entry + 616,4,[]⟩,
   ⟨b.entry + 620,4,[]⟩]

theorem relativeScope (e : Loaded load a) :
    Scoped os.profile a.b (relativeLog a.b os) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 612) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.slot os.profile 40,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
  refine Scoped.cons (g.observed (d := 616) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 620) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem relative (e : Loaded load a) (c : Posted a s 612 d i start critical)
    (startLe : a.b.start ≤ start) (stopLe : a.b.start ≤ d.stop)
    (base : wordAt (bytes s.mem) (a.b.slot os.profile 40) = BitVec.ofNat 64 a.b.start) :
    ∃ t, Runs a (relativeLog a.b os) s t ∧ bytes t.mem = bytes s.mem ∧
      Relative a t d i ⟨true,start-a.b.start,d.stop-a.b.start⟩ := by
  have b := c.ready
  have h := b.active
  have g := e.geometry
  have cell := (g.slotInside (off := 40) (n := 8) (by decide) (by decide)).2
  have p := h.atPC
  have ptr : s.sp+40 = a.b.slot os.profile 40 := by rw [h.stack];exact slotAt a.b os 40
  have read : s.mem.read64 (a.b.slot os.profile 40) = BitVec.ofNat 64 a.b.start :=
    (read_word _ _ (subvalid g.stack cell)).trans base
  let u154 := opf94017e9 s
  have r153 := site153 e p (aligned_sp e h.stack) (by rw [ptr];exact Framed.read e p.frame _ _ (.inr (.inr cell)))
  have p154 : At a u154 616 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u155 := opcb090084 u154
  have r154 := site154 e p154
  have p155 : At a u155 620 := by
    refine ⟨?_,p154.live,p154.frame⟩
    change u154.pc + 4 = _
    rw [p154.pc,BitVec.add_assoc]
    rfl
  let u156 := opcb0900a5 u155
  have r155 := site155 e p155
  have p156 : At a u156 624 := by
    refine ⟨?_,p155.live,p155.frame⟩
    change u155.pc + 4 = _
    rw [p155.pc,BitVec.add_assoc]
    rfl
  have run := r153.append (r154.append (r155))
  simp only [observe,ptr] at run
  have live : Live a u156 624 := ⟨p156,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  refine ⟨u156,run,rfl,⟨live,b.base,b.pos,b.stop,b.table⟩,c.limit,?_,?_⟩
  · change reg s 4 - s.mem.read64 (s.sp+40) = _
    rw [ptr,read,c.lo];exact subtractStart startLe
  · change reg s 5 - s.mem.read64 (s.sp+40) = _
    rw [ptr,read,c.hi];exact subtractStart stopLe

end Quic.CertExts.ARM64
