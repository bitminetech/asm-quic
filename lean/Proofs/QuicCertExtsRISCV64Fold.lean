import Proofs.QuicCertExtsRISCV64Bits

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



variable {pos width stop n cursor : Nat} {prev v : UInt8} {acc : Address}

def foldLog (b : Buffers) : List Event :=
  [⟨b.entry + 224,4,[]⟩,
   ⟨b.entry + 226,4,[]⟩,
   ⟨b.entry + 230,4,[]⟩,
   ⟨b.entry + 234,2,[]⟩,
   ⟨b.entry + 236,4,[]⟩]

theorem foldScope (e : Loaded load a) :
    Scoped .linuxRV a.b (foldLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 224) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 226) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 230) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 234) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 236) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem foldByte (e : Loaded load a) (c : Fetched a s 224 pos width stop n cursor prev acc v)
    (room : cursor < pos+width) (fit : pos+width < 2^64) :
    ∃ t, Runs a (foldLog a.b) s t ∧ bytes a t = bytes a s ∧
      Folding a t (if cursor+1 < pos+width then 204 else 240)
        pos width stop n (cursor+1) v (pushByte acc v) := by
  have d := c.folding
  have h := d.measured.ready.active
  have cond : decide ((BitVec.ofNat 64 (cursor+1)).toNat < (BitVec.ofNat 64 (pos+width)).toNat) =
      decide (cursor+1 < pos+width) := by
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit,
      Nat.mod_eq_of_lt (by omega : cursor+1 < 2^64)]
  have p85 : At (a := a) load s 224 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have lhs85 : HasWord s 26 (acc) := d.packedWord
  obtain ⟨r85,p86⟩ := one_slli e p85 (by decide) (src := 26) (dst := 26)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs85 (8) rfl
  let u86 := regStep load.actualEntry 224 s 26 (acc <<< 8)
  change At (a := a) load u86 226 at p86
  have lhs86 : HasWord u86 26 (acc <<< 8) := word_set (n := 26) (validReg _ (by decide)) _
  have rhs86 : HasWord u86 7 (v.toBitVec.setWidth 64) := (c.octet).regKeep (by decide)
  obtain ⟨r86,p87⟩ := one_or e p86 (by decide) (lhs := 26) (rhs := 7) (dst := 26)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs86 rhs86 rfl
  let u87 := regStep load.actualEntry 226 u86 26 (pushByte acc v)
  change At (a := a) load u87 230 at p87
  have lhs87 : HasWord u87 7 (v.toBitVec.setWidth 64) := ((c.octet).regKeep (by decide)).regKeep (by decide)
  obtain ⟨r87,p88⟩ := one_andi e p87 (by decide) (src := 7) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs87 (128) rfl
  let u88 := regStep load.actualEntry 230 u87 6 (v.toBitVec.setWidth 64 &&& 128#64)
  change At (a := a) load u88 234 at p88
  have lhs88 : HasWord u88 5 (BitVec.ofNat 64 cursor) := (((d.index).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  obtain ⟨r88,p89⟩ := one_addi e p88 (by decide) (src := 5) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs88 (1) rfl
  have idx : BitVec.ofNat 64 cursor + sign_extend (m := 64) (1 : BitVec 12) = BitVec.ofNat 64 (cursor+1) := by
    rw [BitVec.ofNat_add];rfl
  rw [idx] at r88 p89
  let u89 := regStep load.actualEntry 234 u88 5 (BitVec.ofNat 64 (cursor+1))
  change At (a := a) load u89 236 at p89
  have lhs : HasWord u89 5 (BitVec.ofNat 64 (cursor+1)) := word_set (n := 5) (validReg _ (by decide)) _
  have rhs : HasWord u89 18 (BitVec.ofNat 64 (pos+width)) := ((((d.measured.ready.pos).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  obtain ⟨q,f⟩ := one_bltu e p89 (by decide) (lhs := 5) (rhs := 18) (target := 204)
    (-32) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    lhs rhs rfl (pc_relative _ _ rfl) (by decide)
  simp only [cond,decide_eq_true_eq] at q f
  have path := r85.append (r86.append (r87.append (r88.append (q))))
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have full : Runs a (foldLog a.b) s (if cursor+1 < pos+width then
      jumpStep load.actualEntry 236 u89 (address load.actualEntry 204) else skipStep load.actualEntry 236 u89) := by
    unfold foldLog;rw [e.link.current];exact path
  by_cases take : cursor+1 < pos+width
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    refine ⟨_,full,rfl,⟨⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,?_,?_,?_,?_⟩,?_,?_,?_⟩,?_,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact jump_keeps (((((h.stack).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (((((h.out).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (((((d.measured.ready.base).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (((((d.measured.ready.pos).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (((((d.measured.ready.stop).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (((((d.measured.ready.table).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (((((d.measured.limit).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (((((d.measured.first).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (((((d.measured.widthWord).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (lhs) (by decide) (by decide)
    · exact jump_keeps ((word_set (n := 6) (validReg _ (by decide)) _).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (((word_set (n := 26) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    refine ⟨_,full,rfl,⟨⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,?_,?_,?_,?_⟩,?_,?_,?_⟩,?_,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact skip_keeps (((((h.stack).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (((((h.out).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (((((d.measured.ready.base).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (((((d.measured.ready.pos).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (((((d.measured.ready.stop).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (((((d.measured.ready.table).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (((((d.measured.limit).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (((((d.measured.first).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (((((d.measured.widthWord).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (lhs) (by decide) (by decide)
    · exact skip_keeps ((word_set (n := 6) (validReg _ (by decide)) _).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (((word_set (n := 26) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)

end Quic.CertExts.RISCV64
