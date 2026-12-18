import Proofs.QuicCertExtsRISCV64Measured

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



structure Width (a : Invocation) (s : RAMMachine) (off i pos width stop n : Nat) : Prop where
  ready : Ready a s off i n
  limit : HasWord s 20 (BitVec.ofNat 64 stop)
  first : HasWord s 23 (BitVec.ofNat 64 pos)
  widthWord : HasWord s 24 (BitVec.ofNat 64 width)
  cursor : HasWord s 15 (BitVec.ofNat 64 (pos+width))

def widthLog (b : Buffers) : List Event :=
  [⟨b.entry + 186,2,[]⟩,
   ⟨b.entry + 188,4,[]⟩,
   ⟨b.entry + 192,4,[]⟩]

theorem widthScope (e : Loaded load a) :
    Scoped .linuxRV a.b (widthLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 186) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 188) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 192) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem widthTest (e : Loaded load a) {i n tag pos width stop : Nat}
    (c : Ready a s 186 i n) (lim : HasWord s 20 (BitVec.ofNat 64 stop))
    (vals : Values s tag pos (pos+width)) (small : width ≤ 2048) :
    ∃ t, Runs a (widthLog a.b) s t ∧ Work .linuxRV a.b (bytes a s) (bytes a t) ∧
      Width a t (if width = 0 then 562 else 196) i pos width stop n := by
  have h := c.active
  have test : BitVec.ofNat 64 width = 0#64 ↔ width = 0 :=
    natWord (j := 0) (by omega) (by decide)
  have p73 : At (a := a) load s 186 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have rhs73 : HasWord s 14 (BitVec.ofNat 64 pos) := vals.firstWord
  obtain ⟨r73,p74⟩ := one_add e p73 (by decide) (lhs := 0) (rhs := 14) (dst := 23)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl rhs73 rfl
  rw [BitVec.zero_add] at r73 p74
  let u74 := regStep load.actualEntry 186 s 23 (BitVec.ofNat 64 pos)
  change At (a := a) load u74 188 at p74
  have lhs74 : HasWord u74 15 (BitVec.ofNat 64 (pos+width)) := (vals.lastWord).regKeep (by decide)
  have rhs74 : HasWord u74 14 (BitVec.ofNat 64 pos) := (vals.firstWord).regKeep (by decide)
  obtain ⟨r74,p75⟩ := one_sub e p74 (by decide) (lhs := 15) (rhs := 14) (dst := 24)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs74 rhs74 rfl
  rw [spanSubtract] at r74 p75
  let u75 := regStep load.actualEntry 188 u74 24 (BitVec.ofNat 64 width)
  change At (a := a) load u75 192 at p75
  have w : HasWord u75 24 (BitVec.ofNat 64 width) := word_set (validReg _ (by decide)) _
  obtain ⟨q,f⟩ := one_branch e p75 (by decide) (lhs := 24) (rhs := 0) (target := 562)
    .eq 370 _ 0#64 (.inr (validReg _ (by decide))) (.inl rfl)
    w rfl rfl (pc_relative _ _ rfl) (by decide)
  have flag : decide (BitVec.ofNat 64 width = 0#64) = decide (width = 0) := decide_eq_decide.mpr test
  simp only [Quic.HeapFree.RISCV64.Condition.holds,flag,decide_eq_true_eq] at q f
  have path := r73.append (r74.append (q))
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have full : Runs a (widthLog a.b) s (if width = 0 then
      jumpStep load.actualEntry 192 u75 (address load.actualEntry 562) else skipStep load.actualEntry 192 u75) := by
    unfold widthLog
    rw [e.link.current]; exact path
  by_cases take : width = 0
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    refine ⟨_,full,ChangedWithin.refl _ _ _,⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact jump_keeps (((h.stack).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (((h.out).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (((c.base).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (((c.pos).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (((c.stop).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (((c.table).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (((lim).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((word_set (n := 23) (validReg _ (by decide)) _).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (w) (by decide) (by decide)
    · exact jump_keeps (((vals.lastWord).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    refine ⟨_,full,ChangedWithin.refl _ _ _,⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact skip_keeps (((h.stack).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (((h.out).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (((c.base).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (((c.pos).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (((c.stop).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (((c.table).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (((lim).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((word_set (n := 23) (validReg _ (by decide)) _).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (w) (by decide) (by decide)
    · exact skip_keeps (((vals.lastWord).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)

end Quic.CertExts.RISCV64
