import Proofs.QuicCertExtsRISCV64Byte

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



structure Fetched (a : Invocation) (s : RAMMachine) (off pos width stop n cursor : Nat)
    (prev : UInt8) (acc : Address) (v : UInt8) : Prop where
  folding : Folding a s off pos width stop n cursor prev acc
  octet : HasWord s 7 (v.toBitVec.setWidth 64)

def fetchLog (b : Buffers) (cursor : Nat) : List Event :=
  [⟨b.entry + 204,4,[]⟩,
   ⟨b.entry + 208,4,[(.read,inputAt b cursor,1)]⟩]

theorem fetchScope (e : Loaded load a) {cursor : Nat} (fit : cursor < a.b.extent) :
    Scoped .linuxRV a.b (fetchLog a.b cursor) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 204) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 208) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,inputAt a.b cursor,1) from .inr (.inl (g.windowRead fit))))) ?_
  exact Scoped.empty

variable {pos width stop n cursor : Nat} {prev v : UInt8} {acc : Address}

theorem fetchByte (e : Loaded load a) (c : Folding a s 204 pos width stop n cursor prev acc)
    (sample : Sample a.b (original a) cursor v) :
    ∃ t, Runs a (fetchLog a.b cursor) s t ∧ bytes a t = bytes a s ∧
      Fetched a t 212 pos width stop n cursor prev acc v := by
  have b := c.measured.ready
  have h := b.active
  have p : At (a := a) load s 204 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨r,m⟩ := one_add e p (by decide) (lhs := 9) (rhs := 5) (dst := 7)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ b.base c.index rfl
  let u := regStep load.actualEntry 204 s 7 (inputAt a.b cursor)
  change At (a := a) load u 208 at m
  have ptr : HasWord u 7 (inputAt a.b cursor) := word_set (validReg _ (by decide)) _
  have see : reg u .x7 = inputAt a.b cursor := by
    change u.regs.get? .x7 = some (inputAt a.b cursor) at ptr
    simp [reg,ptr]
  have grant : canRead a.b (inputAt a.b cursor) 1 :=
    ⟨.inl rfl,Nat.mod_one _,.inr (.inl (e.geometry.windowRead sample.fits))⟩
  obtain ⟨q,f⟩ := one_load1 e m (by decide) (src := 7) (dst := 7)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr 0 rfl _
    (BitVec.add_zero _) grant (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have val : mappedBytes (mapping a u) (inputAt a.b cursor) 1 = v.toBitVec :=
    sourceByte (s := u) e sample h.bank
  rw [val] at q f
  let t := regStep load.actualEntry 208 u 7 (v.toBitVec.setWidth 64)
  have path := r.append q
  simp only [observe,e.width,List.cons_append,List.nil_append,see] at path
  refine ⟨t,?_,rfl,⟨⟨⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,
    ?_,?_,?_,?_⟩,?_,?_,?_⟩,?_,?_,?_⟩,word_set (validReg _ (by decide)) _⟩
  · unfold fetchLog;rw [e.link.current];exact path
  · rw [e.link.current];exact f.pc
  · exact ((h.stack).regKeep (by decide)).regKeep (by decide)
  · exact ((h.out).regKeep (by decide)).regKeep (by decide)
  · exact ((c.measured.ready.base).regKeep (by decide)).regKeep (by decide)
  · exact ((c.measured.ready.pos).regKeep (by decide)).regKeep (by decide)
  · exact ((c.measured.ready.stop).regKeep (by decide)).regKeep (by decide)
  · exact ((c.measured.ready.table).regKeep (by decide)).regKeep (by decide)
  · exact ((c.measured.limit).regKeep (by decide)).regKeep (by decide)
  · exact ((c.measured.first).regKeep (by decide)).regKeep (by decide)
  · exact ((c.measured.widthWord).regKeep (by decide)).regKeep (by decide)
  · exact ((c.index).regKeep (by decide)).regKeep (by decide)
  · exact ((c.prior).regKeep (by decide)).regKeep (by decide)
  · exact ((c.packedWord).regKeep (by decide)).regKeep (by decide)

end Quic.CertExts.RISCV64
