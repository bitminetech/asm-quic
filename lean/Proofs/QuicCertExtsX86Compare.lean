import Proofs.QuicCertExtsX86ReadRow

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



variable {d : Target} {j old len k : Nat} {x y : UInt8}

def pointLog (b : Buffers) : List Event :=
  [⟨b.entry + 433,3,[]⟩,
   ⟨b.entry + 436,4,[]⟩,
   ⟨b.entry + 440,2,[]⟩]

theorem pointScope (e : Loaded load a) :
    Scoped os.profile a.b (pointLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 433) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 436) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 440) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem point (e : Loaded load a) (c : Selected a s 433 d j old len) :
    ∃ t, Runs a (pointLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧
      Comparing a t 442 d j old 0 := by
  have look := c.search.lookup
  have key := look.key
  have b0 := key.measured.ready
  have h := b0.active
  have p := h.atPC
  let u105 := op4801d9 s
  have r104 := site104 e p
  have p105 : At a u105 436 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u106 := op4a8d1403 u105
  have r105 := site105 e p105
  have p106 : At a u106 440 := by
    refine ⟨?_,p105.live,p105.frame⟩
    change u105.rip + 4 = _
    rw [p105.pc,BitVec.add_assoc]
    rfl
  let u107 := op31f6 u106
  have r106 := site106 e p106
  have p107 : At a u107 442 := by
    refine ⟨?_,p106.live,p106.frame⟩
    change u106.rip + 2 = _
    rw [p106.pc,BitVec.add_assoc]
    rfl
  have run := r104.append (r105.append (r106))
  simp only [observe,p.pc,p105.pc,p106.pc,List.cons_append,List.nil_append] at run
  have live : Live a u107 442 := ⟨p107,h.stack,h.bank,h.ambient,h.out⟩
  have held : Lookup a u107 442 d :=
    ⟨⟨⟨⟨live,key.measured.ready.base,key.measured.ready.pos,key.measured.ready.stop,key.measured.ready.table⟩,key.measured.limit,key.measured.first,key.measured.widthWord⟩,key.packedWord⟩,look.firstReg,look.sizeReg⟩
  refine ⟨_,run,rfl,⟨held,c.search.index⟩,?_,?_,rfl⟩
  · change s.regs.rcx+s.regs.rbx = _
    rw [b0.base,c.offset,BitVec.add_comm];rfl
  · change s.regs.rbx+s.regs.r8 = _
    rw [b0.base,look.firstReg];rfl

def bumpLog (b : Buffers) : List Event :=
  [⟨b.entry + 457,3,[]⟩]

theorem bumpScope (e : Loaded load a) :
    Scoped os.profile a.b (bumpLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 457) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem bump (e : Loaded load a) (c : Comparing a s 457 d j old k) :
    ∃ t, Runs a (bumpLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧
      Comparing a t 460 d j old (k+1) := by
  have look := c.search.lookup
  have key := look.key
  have b0 := key.measured.ready
  have h := b0.active
  have p := h.atPC
  let u112 := op48ffc6 s
  have r111 := site111 e p
  have p112 : At a u112 460 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r111
  simp only [observe,p.pc] at run
  have live : Live a u112 460 := ⟨p112,h.stack,h.bank,h.ambient,h.out⟩
  have held : Lookup a u112 460 d :=
    ⟨⟨⟨⟨live,key.measured.ready.base,key.measured.ready.pos,key.measured.ready.stop,key.measured.ready.table⟩,key.measured.limit,key.measured.first,key.measured.widthWord⟩,key.packedWord⟩,look.firstReg,look.sizeReg⟩
  refine ⟨_,run,rfl,⟨held,c.search.index⟩,c.left,c.right,?_⟩
  change s.regs.rsi+1 = _
  rw [c.index,BitVec.ofNat_add];rfl

def duplicateLog (b : Buffers) : List Event :=
  [⟨b.entry + 465,5,[]⟩]

theorem duplicateScope (e : Loaded load a) :
    Scoped os.profile a.b (duplicateLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 465) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem duplicate (e : Loaded load a) (c : Live a s 465) :
    ∃ t, Runs a (duplicateLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧
      Live a t 864 := by
  have h := c
  have p := h.atPC
  have dest : s.rip + 5 + 394 = a.b.entry + 864 := by
    rw [p.pc];unfold buffers;bv_omega
  have run := site114 e p (by rw [dest];exact canonicalSite e _ (by decide))
  simp only [observe,p.pc] at run
  have atPC : At a (ope98a010000 s) 864 := ⟨dest,p.live,p.frame⟩
  exact ⟨_,run,rfl,⟨atPC,h.stack,h.bank,h.ambient,h.out⟩⟩

end Quic.CertExts.X86_64
