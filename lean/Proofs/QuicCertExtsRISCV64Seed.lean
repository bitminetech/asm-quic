import Proofs.QuicCertExtsRISCV64Width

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



structure Folding (a : Invocation) (s : RAMMachine) (off pos width stop n cursor : Nat)
    (prev : UInt8) (acc : Address) : Prop where
  measured : Measured a s off pos width stop n
  index : HasWord s 5 (BitVec.ofNat 64 cursor)
  prior : HasWord s 6 (prev.toBitVec.setWidth 64 &&& 128#64)
  packedWord : HasWord s 26 (acc)

def seedLog (b : Buffers) : List Event :=
  [⟨b.entry + 196,4,[]⟩,
   ⟨b.entry + 198,2,[]⟩,
   ⟨b.entry + 200,4,[]⟩,
   ⟨b.entry + 202,2,[]⟩]

theorem seedScope (e : Loaded load a) :
    Scoped .linuxRV a.b (seedLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 196) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 198) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 200) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 202) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem seed (e : Loaded load a) {i n pos width stop : Nat}
    (c : Width a s 196 i pos width stop n) :
    ∃ t, Runs a (seedLog a.b) s t ∧ Work .linuxRV a.b (bytes a s) (bytes a t) ∧
      Folding a t 204 pos width stop n pos 0 0 := by
  have b := c.ready
  have h := b.active
  have p76 : At (a := a) load s 196 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have rhs76 : HasWord s 15 (BitVec.ofNat 64 (pos+width)) := c.cursor
  obtain ⟨r76,p77⟩ := one_add e p76 (by decide) (lhs := 0) (rhs := 15) (dst := 18)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl rhs76 rfl
  rw [BitVec.zero_add] at r76 p77
  let u77 := regStep load.actualEntry 196 s 18 (BitVec.ofNat 64 (pos+width))
  change At (a := a) load u77 198 at p77
  have rhs77 : HasWord u77 23 (BitVec.ofNat 64 pos) := (c.first).regKeep (by decide)
  obtain ⟨r77,p78⟩ := one_add e p77 (by decide) (lhs := 0) (rhs := 23) (dst := 5)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl rhs77 rfl
  rw [BitVec.zero_add] at r77 p78
  let u78 := regStep load.actualEntry 198 u77 5 (BitVec.ofNat 64 pos)
  change At (a := a) load u78 200 at p78
  obtain ⟨r78,p79⟩ := one_addi e p78 (by decide) (src := 0) (dst := 6)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 rfl (0) rfl
  let u79 := regStep load.actualEntry 200 u78 6 (0#64)
  change At (a := a) load u79 202 at p79
  obtain ⟨r79,p80⟩ := one_addi e p79 (by decide) (src := 0) (dst := 26)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 rfl (0) rfl
  let u80 := regStep load.actualEntry 202 u79 26 (0#64)
  change At (a := a) load u80 204 at p80
  have path := r76.append (r77.append (r78.append (r79)))
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  refine ⟨u80,?_,ChangedWithin.refl _ _ _,⟨⟨⟨?_,h.frame.mem p80.frame rfl,?_,h.bank,?_⟩,
    ?_,?_,?_,?_⟩,?_,?_,?_⟩,?_,?_,?_⟩
  · unfold seedLog; rw [e.link.current]; exact path
  · rw [e.link.current]; exact p80.pc
  · exact ((((h.stack).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((((h.out).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((((b.base).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (((word_set (n := 18) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((((b.stop).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((((b.table).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((((c.limit).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((((c.first).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((((c.widthWord).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((word_set (n := 5) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)
  · exact (word_set (n := 6) (validReg _ (by decide)) _).regKeep (by decide)
  · exact word_set (n := 26) (validReg _ (by decide)) _

end Quic.CertExts.RISCV64
