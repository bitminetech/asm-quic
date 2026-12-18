import Proofs.QuicCertExtsX86ReadByte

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


theorem highBit (v : UInt8) (u : Bool) (f : Flags) :
    Cc.ne.eval (Flags.logic .d (Value.trunc .d (Value.trunc .d
      (v.toBitVec.setWidth 64) &&& 128)) u f) = decide (¬v.toNat < 128) := by
  have test (w : Address) :
      Cc.ne.eval (Flags.logic .d w u f) = decide (Value.trunc .d w ≠ 0) := by
    apply Bool.eq_iff_iff.mpr
    simp [Cc.eval, Flags.logic,Flags.fromResult,Value.isZero]
  rw [test]
  exact (show ∀ b : BitVec 8, decide (Value.trunc .d (Value.trunc .d
    (Value.trunc .d (b.setWidth 64) &&& 128)) ≠ 0) = decide (¬b.toNat < 128) by decide +kernel) _

theorem isPadding (v : UInt8) :
    decide (v.toBitVec.setWidth 64 = 128#64) = decide (v = 128) := by
  exact (show ∀ b : BitVec 8,
    decide (b.setWidth 64 = 128#64) = decide (UInt8.ofBitVec b = 128) by decide +kernel) _

variable {pos width stop n cursor : Nat} {prev v : UInt8} {acc : Address}

def continuationLog (b : Buffers) : List Event := [⟨b.entry + 346,6,[]⟩,
   ⟨b.entry + 352,2,[]⟩]

theorem continuationScope (e : Loaded load a) :
    Scoped os.profile a.b (continuationLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 346) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 352) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem continuation (e : Loaded load a) (c : Fetched a s 346 pos width stop n cursor prev acc v) :
    ∃ t, Runs a (continuationLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧
      Fetched a t (if ¬prev.toNat < 128 then 367 else 354) pos width stop n cursor prev acc v := by
  have d := c.folding
  have h := d.measured.ready.active
  have p := h.atPC
  let u84 := opf7c180000000 s
  have r83 := site83 e p
  have p84 : At a u84 352 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 6 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site84 e p84
  have flag : Cc.ne.eval u84.flags = decide (¬prev.toNat < 128) := by
    change Cc.ne.eval (Flags.logic .d (Value.trunc .d (Value.trunc .d s.regs.rcx &&& 128))
      s.undefBit.1 s.flags) = _
    rw [d.prior];exact highBit prev _ _
  let dest := a.b.entry + BitVec.ofNat 64 (if ¬prev.toNat < 128 then 367 else 354)
  let u := {u84 with rip := dest}
  have jump : op750d u84 = u := by
    unfold op750d u dest
    rw [flag,p84.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 352#64 + 2 + 13 = a.b.entry + BitVec.ofNat 64 367 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 367 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r83.append q
  simp only [observe,p.pc,p84.pc,List.cons_append,List.nil_append] at path
  have live : Live a u (if ¬prev.toNat < 128 then 367 else 354) :=
    ⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.ambient,h.out⟩
  have held : Folding a u (if ¬prev.toNat < 128 then 367 else 354) pos width stop n cursor prev acc :=
    ⟨⟨⟨live,d.measured.ready.base,d.measured.ready.pos,d.measured.ready.stop,d.measured.ready.table⟩,d.measured.limit,d.measured.first,d.measured.widthWord⟩,d.index,d.prior,d.packedWord,d.firstReg,d.sizeReg⟩
  exact ⟨u,path,rfl,⟨held,c.octet⟩⟩

def paddingLog (b : Buffers) : List Event := [⟨b.entry + 354,7,[]⟩,
   ⟨b.entry + 361,6,[]⟩]

theorem paddingScope (e : Loaded load a) :
    Scoped os.profile a.b (paddingLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 354) (w := 7) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 361) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem padding (e : Loaded load a) (c : Fetched a s 354 pos width stop n cursor prev acc v) :
    ∃ t, Runs a (paddingLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧
      Fetched a t (if v = 128 then 864 else 367) pos width stop n cursor prev acc v := by
  have d := c.folding
  have h := d.measured.ready.active
  have p := h.atPC
  let u86 := op4981fa80000000 s
  have r85 := site85 e p
  have p86 : At a u86 361 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 7 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site86 e p86
  have flag : Cc.e.eval u86.flags = decide (v = 128) := by
    unfold u86 op4981fa80000000
    dsimp only
    rw [sameWord,c.octet];exact isPadding v
  let dest := a.b.entry + BitVec.ofNat 64 (if v = 128 then 864 else 367)
  let u := {u86 with rip := dest}
  have jump : op0f84f1010000 u86 = u := by
    unfold op0f84f1010000 u dest
    rw [flag,p86.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 361#64 + 6 + 497 = a.b.entry + BitVec.ofNat 64 864 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 864 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r85.append q
  simp only [observe,p.pc,p86.pc,List.cons_append,List.nil_append] at path
  have live : Live a u (if v = 128 then 864 else 367) :=
    ⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.ambient,h.out⟩
  have held : Folding a u (if v = 128 then 864 else 367) pos width stop n cursor prev acc :=
    ⟨⟨⟨live,d.measured.ready.base,d.measured.ready.pos,d.measured.ready.stop,d.measured.ready.table⟩,d.measured.limit,d.measured.first,d.measured.widthWord⟩,d.index,d.prior,d.packedWord,d.firstReg,d.sizeReg⟩
  exact ⟨u,path,rfl,⟨held,c.octet⟩⟩

def unfinishedLog (b : Buffers) : List Event := [⟨b.entry + 385,6,[]⟩,
   ⟨b.entry + 391,6,[]⟩]

theorem unfinishedScope (e : Loaded load a) :
    Scoped os.profile a.b (unfinishedLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 385) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 391) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem unfinished (e : Loaded load a) (c : Folding a s 385 pos width stop n cursor prev acc) :
    ∃ t, Runs a (unfinishedLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧
      Folding a t (if ¬prev.toNat < 128 then 864 else 397) pos width stop n cursor prev acc := by
  have d := c
  have h := d.measured.ready.active
  have p := h.atPC
  let u94 := opf7c180000000 s
  have r93 := site93 e p
  have p94 : At a u94 391 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 6 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site94 e p94
  have flag : Cc.ne.eval u94.flags = decide (¬prev.toNat < 128) := by
    change Cc.ne.eval (Flags.logic .d (Value.trunc .d (Value.trunc .d s.regs.rcx &&& 128))
      s.undefBit.1 s.flags) = _
    rw [d.prior];exact highBit prev _ _
  let dest := a.b.entry + BitVec.ofNat 64 (if ¬prev.toNat < 128 then 864 else 397)
  let u := {u94 with rip := dest}
  have jump : op0f85d3010000 u94 = u := by
    unfold op0f85d3010000 u dest
    rw [flag,p94.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 391#64 + 6 + 467 = a.b.entry + BitVec.ofNat 64 864 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 864 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r93.append q
  simp only [observe,p.pc,p94.pc,List.cons_append,List.nil_append] at path
  have live : Live a u (if ¬prev.toNat < 128 then 864 else 397) :=
    ⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.ambient,h.out⟩
  have held : Folding a u (if ¬prev.toNat < 128 then 864 else 397) pos width stop n cursor prev acc :=
    ⟨⟨⟨live,d.measured.ready.base,d.measured.ready.pos,d.measured.ready.stop,d.measured.ready.table⟩,d.measured.limit,d.measured.first,d.measured.widthWord⟩,d.index,d.prior,d.packedWord,d.firstReg,d.sizeReg⟩
  exact ⟨u,path,rfl,held⟩

end Quic.CertExts.X86_64
