import Proofs.QuicCertExtsRISCV64ReadByte

noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


theorem highBit (v : UInt8) :
    decide (v.toBitVec.setWidth 64 &&& 128#64 ≠ 0#64) = decide (¬v.toNat < 128) := by
  exact (show ∀ b : BitVec 8,
    decide (b.setWidth 64 &&& 128#64 ≠ 0#64) = decide (¬b.toNat < 128) by decide +kernel) _

theorem isPadding (v : UInt8) :
    decide (v.toBitVec.setWidth 64 = 128#64) = decide (v = 128) := by
  exact (show ∀ b : BitVec 8,
    decide (b.setWidth 64 = 128#64) = decide (UInt8.ofBitVec b = 128) by decide +kernel) _

variable {pos width stop n cursor : Nat} {prev v : UInt8} {acc : Address}

def continuationLog (b : Buffers) : List Event := [⟨b.entry + 212,4,[]⟩]

theorem continuationScope (e : Loaded load a) :
    Scoped .linuxRV a.b (continuationLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 212) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem continuation (e : Loaded load a) (c : Fetched a s 212 pos width stop n cursor prev acc v) :
    ∃ t, Runs a (continuationLog a.b) s t ∧ bytes a t = bytes a s ∧
      Fetched a t (if ¬prev.toNat < 128 then 224 else 216) pos width stop n cursor prev acc v := by
  have d := c.folding
  have h := d.measured.ready.active
  have p : At (a := a) load s 212 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨q,f⟩ := one_branch e p (by decide) (lhs := 6) (rhs := 0) (target := 224)
    .ne 12 _ 0#64 (.inr (validReg _ (by decide))) (.inl rfl)
    d.prior rfl rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,highBit prev,decide_eq_true_eq] at q f
  have path := q
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have full : Runs a (continuationLog a.b) s (if ¬prev.toNat < 128 then
      jumpStep load.actualEntry 212 s (address load.actualEntry 224) else skipStep load.actualEntry 212 s) := by
    unfold continuationLog; rw [e.link.current];exact path
  by_cases take : ¬prev.toNat < 128
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    have kept : Kept s (jumpStep load.actualEntry 212 s (address load.actualEntry 224)) := .jump
    have saved := kept
    have live := saved.live (pc := 224) h (by rw [e.link.current]; exact f.pc)
      (h.frame.mem f.frame rfl) h.bank
    have measured := d.measured
    have hold := saved.ready measured.ready live
    refine ⟨_,full,rfl,⟨⟨⟨hold,saved.limit _ measured.limit,saved.oid _ measured.first,
      saved.width _ measured.widthWord⟩,?_,?_,saved.packed _ d.packedWord⟩,?_⟩⟩
    · exact jump_keeps (d.index) (by decide) (by decide)
    · exact jump_keeps (d.prior) (by decide) (by decide)
    · exact jump_keeps (c.octet) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    have kept : Kept s (skipStep load.actualEntry 212 s) := .skip
    have saved := kept
    have live := saved.live (pc := 216) h (by rw [e.link.current]; exact f.pc)
      (h.frame.mem f.frame rfl) h.bank
    have measured := d.measured
    have hold := saved.ready measured.ready live
    refine ⟨_,full,rfl,⟨⟨⟨hold,saved.limit _ measured.limit,saved.oid _ measured.first,
      saved.width _ measured.widthWord⟩,?_,?_,saved.packed _ d.packedWord⟩,?_⟩⟩
    · exact skip_keeps (d.index) (by decide) (by decide)
    · exact skip_keeps (d.prior) (by decide) (by decide)
    · exact skip_keeps (c.octet) (by decide) (by decide)

def paddingLog (b : Buffers) : List Event := [⟨b.entry + 216,4,[]⟩,
   ⟨b.entry + 220,4,[]⟩]

theorem paddingScope (e : Loaded load a) :
    Scoped .linuxRV a.b (paddingLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 216) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 220) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem padding (e : Loaded load a) (c : Fetched a s 216 pos width stop n cursor prev acc v) :
    ∃ t, Runs a (paddingLog a.b) s t ∧ bytes a t = bytes a s ∧
      Fetched a t (if v = 128 then 562 else 224) pos width stop n cursor prev acc v := by
  have d := c.folding
  have h := d.measured.ready.active
  have p : At (a := a) load s 216 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨r,m⟩ := one_addi e p (by decide) (src := 0) (dst := 28) (.inl rfl)
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 128 rfl
  let u := regStep load.actualEntry 216 s 28 128
  change At (a := a) load u 220 at m
  have input : HasWord u 7 (v.toBitVec.setWidth 64) := c.octet.regKeep (by decide)
  have imm : HasWord u 28 (128#64) := word_set (validReg _ (by decide)) _
  obtain ⟨q,f⟩ := one_branch e m (by decide) (lhs := 7) (rhs := 28) (target := 562)
    .eq 342 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    input imm rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,isPadding v,decide_eq_true_eq] at q f
  have path := r.append q
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have full : Runs a (paddingLog a.b) s (if v = 128 then
      jumpStep load.actualEntry 220 u (address load.actualEntry 562) else skipStep load.actualEntry 220 u) := by
    unfold paddingLog; rw [e.link.current];exact path
  by_cases take : v = 128
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    have kept : Kept u (jumpStep load.actualEntry 220 u (address load.actualEntry 562)) := .jump
    have save : Kept s u := by
      constructor <;> intro v hv <;> exact hv.regKeep (by decide)
    have saved := save.chain kept
    have live := saved.live (pc := 562) h (by rw [e.link.current]; exact f.pc)
      (h.frame.mem f.frame rfl) h.bank
    have measured := d.measured
    have hold := saved.ready measured.ready live
    refine ⟨_,full,rfl,⟨⟨⟨hold,saved.limit _ measured.limit,saved.oid _ measured.first,
      saved.width _ measured.widthWord⟩,?_,?_,saved.packed _ d.packedWord⟩,?_⟩⟩
    · exact jump_keeps ((d.index).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((d.prior).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((c.octet).regKeep (by decide)) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    have kept : Kept u (skipStep load.actualEntry 220 u) := .skip
    have save : Kept s u := by
      constructor <;> intro v hv <;> exact hv.regKeep (by decide)
    have saved := save.chain kept
    have live := saved.live (pc := 224) h (by rw [e.link.current]; exact f.pc)
      (h.frame.mem f.frame rfl) h.bank
    have measured := d.measured
    have hold := saved.ready measured.ready live
    refine ⟨_,full,rfl,⟨⟨⟨hold,saved.limit _ measured.limit,saved.oid _ measured.first,
      saved.width _ measured.widthWord⟩,?_,?_,saved.packed _ d.packedWord⟩,?_⟩⟩
    · exact skip_keeps ((d.index).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((d.prior).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((c.octet).regKeep (by decide)) (by decide) (by decide)

def unfinishedLog (b : Buffers) : List Event := [⟨b.entry + 240,4,[]⟩]

theorem unfinishedScope (e : Loaded load a) :
    Scoped .linuxRV a.b (unfinishedLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 240) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem unfinished (e : Loaded load a) (c : Folding a s 240 pos width stop n cursor prev acc) :
    ∃ t, Runs a (unfinishedLog a.b) s t ∧ bytes a t = bytes a s ∧
      Folding a t (if ¬prev.toNat < 128 then 562 else 244) pos width stop n cursor prev acc := by
  have d := c
  have h := d.measured.ready.active
  have p : At (a := a) load s 240 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨q,f⟩ := one_branch e p (by decide) (lhs := 6) (rhs := 0) (target := 562)
    .ne 322 _ 0#64 (.inr (validReg _ (by decide))) (.inl rfl)
    d.prior rfl rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,highBit prev,decide_eq_true_eq] at q f
  have path := q
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have full : Runs a (unfinishedLog a.b) s (if ¬prev.toNat < 128 then
      jumpStep load.actualEntry 240 s (address load.actualEntry 562) else skipStep load.actualEntry 240 s) := by
    unfold unfinishedLog; rw [e.link.current];exact path
  by_cases take : ¬prev.toNat < 128
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    have kept : Kept s (jumpStep load.actualEntry 240 s (address load.actualEntry 562)) := .jump
    have saved := kept
    have live := saved.live (pc := 562) h (by rw [e.link.current]; exact f.pc)
      (h.frame.mem f.frame rfl) h.bank
    have measured := d.measured
    have hold := saved.ready measured.ready live
    refine ⟨_,full,rfl,⟨⟨hold,saved.limit _ measured.limit,saved.oid _ measured.first,
      saved.width _ measured.widthWord⟩,?_,?_,saved.packed _ d.packedWord⟩⟩
    · exact jump_keeps (d.index) (by decide) (by decide)
    · exact jump_keeps (d.prior) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    have kept : Kept s (skipStep load.actualEntry 240 s) := .skip
    have saved := kept
    have live := saved.live (pc := 244) h (by rw [e.link.current]; exact f.pc)
      (h.frame.mem f.frame rfl) h.bank
    have measured := d.measured
    have hold := saved.ready measured.ready live
    refine ⟨_,full,rfl,⟨⟨hold,saved.limit _ measured.limit,saved.oid _ measured.first,
      saved.width _ measured.widthWord⟩,?_,?_,saved.packed _ d.packedWord⟩⟩
    · exact skip_keeps (d.index) (by decide) (by decide)
    · exact skip_keeps (d.prior) (by decide) (by decide)

end Quic.CertExts.RISCV64
