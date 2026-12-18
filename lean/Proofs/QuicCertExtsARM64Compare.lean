import Proofs.QuicCertExtsARM64ReadRow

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



variable {d : Target} {j old len k : Nat} {x y : UInt8}

def pointLog (b : Buffers) : List Event :=
  [⟨b.entry + 348,4,[]⟩,
   ⟨b.entry + 352,4,[]⟩,
   ⟨b.entry + 356,4,[]⟩]

theorem pointScope (e : Loaded load a) :
    Scoped os.profile a.b (pointLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 348) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 352) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 356) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem point (e : Loaded load a) (c : Selected a s 348 d j old len) :
    ∃ t, Runs a (pointLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧
      Comparing a t 360 d j old 0 := by
  have look := c.search.lookup
  have key := look.key
  have b0 := key.measured.ready
  have h := b0.active
  have p := h.atPC
  let u88 := op8b0a026a s
  have r87 := site87 e p
  have p88 : At a u88 352 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u89 := op8b19026b u88
  have r88 := site88 e p88
  have p89 : At a u89 356 := by
    refine ⟨?_,p88.live,p88.frame⟩
    change u88.pc + 4 = _
    rw [p88.pc,BitVec.add_assoc]
    rfl
  let u90 := opd280000c u89
  have r89 := site89 e p89
  have p90 : At a u90 360 := by
    refine ⟨?_,p89.live,p89.frame⟩
    change u89.pc + 4 = _
    rw [p89.pc,BitVec.add_assoc]
    rfl
  have run := r87.append (r88.append (r89))
  have live : Live a u90 360 := ⟨p90,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  have held : Lookup a u90 360 d :=
    ⟨⟨⟨⟨live,key.measured.ready.base,key.measured.ready.pos,key.measured.ready.stop,key.measured.ready.table⟩,key.measured.limit,key.measured.first,key.measured.widthWord⟩,key.packedWord⟩⟩
  refine ⟨_,run,rfl,⟨held,c.search.index⟩,?_,?_,rfl⟩
  · change reg s 19+reg s 10 = _
    rw [b0.base,c.offset];rfl
  · change reg s 19+reg s 25 = _
    rw [b0.base,key.measured.first];rfl

def bumpLog (b : Buffers) : List Event :=
  [⟨b.entry + 376,4,[]⟩]

theorem bumpScope (e : Loaded load a) :
    Scoped os.profile a.b (bumpLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 376) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem bump (e : Loaded load a) (c : Comparing a s 376 d j old k) :
    ∃ t, Runs a (bumpLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧
      Comparing a t 380 d j old (k+1) := by
  have look := c.search.lookup
  have key := look.key
  have b0 := key.measured.ready
  have h := b0.active
  have p := h.atPC
  let u95 := op9100058c s
  have r94 := site94 e p
  have p95 : At a u95 380 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r94
  have live : Live a u95 380 := ⟨p95,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  have held : Lookup a u95 380 d :=
    ⟨⟨⟨⟨live,key.measured.ready.base,key.measured.ready.pos,key.measured.ready.stop,key.measured.ready.table⟩,key.measured.limit,key.measured.first,key.measured.widthWord⟩,key.packedWord⟩⟩
  refine ⟨_,run,rfl,⟨held,c.search.index⟩,c.left,c.right,?_⟩
  change reg s 12+1 = _
  rw [c.index,BitVec.ofNat_add];rfl

def duplicateLog (b : Buffers) : List Event :=
  [⟨b.entry + 388,4,[]⟩]

theorem duplicateScope (e : Loaded load a) :
    Scoped os.profile a.b (duplicateLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 388) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem duplicate (e : Loaded load a) (c : Live a s 388) :
    ∃ t, Runs a (duplicateLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧
      Live a t 728 := by
  have h := c
  have p := h.atPC
  have run := site97 e p
  have atPC : At a (op14000055 s) 728 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 340 = _
    rw [p.pc,BitVec.add_assoc];rfl
  exact ⟨_,run,rfl,⟨atPC,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩⟩

end Quic.CertExts.ARM64
