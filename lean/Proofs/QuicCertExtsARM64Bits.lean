import Proofs.QuicCertExtsARM64ReadByte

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


theorem highBit (v : UInt8) :
    ((v.toBitVec.setWidth 64).setWidth 32).getLsbD 7 = decide (¬v.toNat < 128) := by
  exact (show ∀ b : BitVec 8,
    ((b.setWidth 64).setWidth 32).getLsbD 7 = decide (¬b.toNat < 128) by decide +kernel) _

theorem isPadding (v : UInt8) :
    decide (v.toBitVec.setWidth 64 = 128#64) = decide (v = 128) := by
  exact (show ∀ b : BitVec 8,
    decide (b.setWidth 64 = 128#64) = decide (UInt8.ofBitVec b = 128) by decide +kernel) _

variable {pos width stop n cursor : Nat} {prev v : UInt8} {acc : Address}

def continuationLog (b : Buffers) : List Event := [⟨b.entry + 276,4,[]⟩]

theorem continuationScope (e : Loaded load a) :
    Scoped os.profile a.b (continuationLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 276) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem continuation (e : Loaded load a) (c : Fetched a s 276 pos width stop n cursor prev acc v) :
    ∃ t, Runs a (continuationLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧
      Fetched a t (if ¬prev.toNat < 128 then 288 else 280) pos width stop n cursor prev acc v := by
  have d := c.folding
  have h := d.measured.ready.active
  have p := h.atPC
  have q := site69 e p
  have flag : ((reg s 10).setWidth 32).getLsbD 7 = decide (¬prev.toNat < 128) := by
    rw [d.prior];exact highBit prev
  let dest := a.b.entry + BitVec.ofNat 64 (if ¬prev.toNat < 128 then 288 else 280)
  let u := {s with pc := dest}
  have jump : op3738006a s = u := by
    unfold op3738006a u dest
    rw [flag,p.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := q
  have live : Live a u (if ¬prev.toNat < 128 then 288 else 280) :=
    ⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  have held : Folding a u (if ¬prev.toNat < 128 then 288 else 280) pos width stop n cursor prev acc :=
    ⟨⟨⟨live,d.measured.ready.base,d.measured.ready.pos,d.measured.ready.stop,d.measured.ready.table⟩,d.measured.limit,d.measured.first,d.measured.widthWord⟩,d.index,d.prior,d.packedWord⟩
  exact ⟨u,path,rfl,⟨held,c.octet⟩⟩

def paddingLog (b : Buffers) : List Event := [⟨b.entry + 280,4,[]⟩,
   ⟨b.entry + 284,4,[]⟩]

theorem paddingScope (e : Loaded load a) :
    Scoped os.profile a.b (paddingLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 280) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 284) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem padding (e : Loaded load a) (c : Fetched a s 280 pos width stop n cursor prev acc v) :
    ∃ t, Runs a (paddingLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧
      Fetched a t (if v = 128 then 728 else 288) pos width stop n cursor prev acc v := by
  have d := c.folding
  have h := d.measured.ready.active
  have p := h.atPC
  let u71 := opf102017f s
  have r70 := site70 e p
  have p71 : At a u71 284 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site71 e p71
  have flag : ConditionHolds .EQ u71.pstate = decide (v = 128) := by
    unfold u71 opf102017f
    dsimp only
    rw [sameWord,c.octet];exact isPadding v
  let dest := a.b.entry + BitVec.ofNat 64 (if v = 128 then 728 else 288)
  let u := {u71 with pc := dest}
  have jump : op54000de0 u71 = u := by
    unfold op54000de0 u dest
    rw [flag,p71.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r70.append q
  have live : Live a u (if v = 128 then 728 else 288) :=
    ⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  have held : Folding a u (if v = 128 then 728 else 288) pos width stop n cursor prev acc :=
    ⟨⟨⟨live,d.measured.ready.base,d.measured.ready.pos,d.measured.ready.stop,d.measured.ready.table⟩,d.measured.limit,d.measured.first,d.measured.widthWord⟩,d.index,d.prior,d.packedWord⟩
  exact ⟨u,path,rfl,⟨held,c.octet⟩⟩

def unfinishedLog (b : Buffers) : List Event := [⟨b.entry + 312,4,[]⟩]

theorem unfinishedScope (e : Loaded load a) :
    Scoped os.profile a.b (unfinishedLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 312) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem unfinished (e : Loaded load a) (c : Folding a s 312 pos width stop n cursor prev acc) :
    ∃ t, Runs a (unfinishedLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧
      Folding a t (if ¬prev.toNat < 128 then 728 else 316) pos width stop n cursor prev acc := by
  have d := c
  have h := d.measured.ready.active
  have p := h.atPC
  have q := site78 e p
  have flag : ((reg s 10).setWidth 32).getLsbD 7 = decide (¬prev.toNat < 128) := by
    rw [d.prior];exact highBit prev
  let dest := a.b.entry + BitVec.ofNat 64 (if ¬prev.toNat < 128 then 728 else 316)
  let u := {s with pc := dest}
  have jump : op37380d0a s = u := by
    unfold op37380d0a u dest
    rw [flag,p.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := q
  have live : Live a u (if ¬prev.toNat < 128 then 728 else 316) :=
    ⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  have held : Folding a u (if ¬prev.toNat < 128 then 728 else 316) pos width stop n cursor prev acc :=
    ⟨⟨⟨live,d.measured.ready.base,d.measured.ready.pos,d.measured.ready.stop,d.measured.ready.table⟩,d.measured.limit,d.measured.first,d.measured.widthWord⟩,d.index,d.prior,d.packedWord⟩
  exact ⟨u,path,rfl,held⟩

end Quic.CertExts.ARM64
