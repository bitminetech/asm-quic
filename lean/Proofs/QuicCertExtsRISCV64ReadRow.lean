import Proofs.QuicCertExtsRISCV64RowChecks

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



variable {d : Target} {j old len k : Nat} {x y : UInt8}

def rowLog (b : Buffers)  (j : Nat) : List Event :=
  [⟨b.entry + 252,4,[(.read,rowAt .linuxRV b j,2)]⟩,
   ⟨b.entry + 256,4,[(.read,rowAt .linuxRV b j + 2,2)]⟩,
   ⟨b.entry + 260,4,[]⟩]

theorem rowScope (e : Loaded load a) {j : Nat} (lt : j < 292) :
    Scoped .linuxRV a.b (rowLog a.b j) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 252) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,rowAt .linuxRV a.b j,2) from .inr (.inr (cells g lt).1.stack)))) ?_
  refine Scoped.cons (g.observed (d := 256) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,rowAt .linuxRV a.b j + 2,2) from .inr (.inr (cells g lt).2.stack)))) ?_
  refine Scoped.cons (g.observed (d := 260) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem readRow (e : Loaded load a) (c : Searching a s 252 d j) (lt : j < 292)
    (first : readLE (bytes a s) ((a.b.stage .linuxRV).toNat + 96 + 4*j) 2 = old)
    (size : readLE (bytes a s) ((a.b.stage .linuxRV).toNat + 96 + 4*j + 2) 2 = len) :
    ∃ t, Runs a (rowLog a.b j) s t ∧ bytes a t = bytes a s ∧
      Selected a t 262 d (j+1) old len := by
  have look := c.lookup
  have key := look.key
  have h := key.measured.ready.active
  obtain ⟨left,right⟩ := cells e.geometry lt
  have p93 : At (a := a) load s 252 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have index93 : HasWord s 5 (rowAt .linuxRV a.b j) := c.index
  have see93 : reg s .x5 = rowAt .linuxRV a.b j := by
    change s.regs.get? .x5 = some (rowAt .linuxRV a.b j) at index93
    simp [reg,index93]
  have grant93 : canRead a.b (rowAt .linuxRV a.b j) 2 :=
    ⟨.inr (.inl rfl),left.aligned,.inr (.inr left.stack)⟩
  obtain ⟨r93,p94⟩ := one_load2 e p93 (by decide) (src := 5) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ index93 0 rfl (rowAt .linuxRV a.b j)
    (BitVec.add_zero _) grant93 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have val93 : (mappedBytes (mapping a s) (rowAt .linuxRV a.b j) 2).zeroExtend 64 = BitVec.ofNat 64 old :=
    readCell (s := s) e left first
  rw [val93] at r93 p94
  let u94 := regStep load.actualEntry 252 s 6 (BitVec.ofNat 64 old)
  change At (a := a) load u94 256 at p94
  have index94 : HasWord u94 5 (rowAt .linuxRV a.b j) := (c.index).regKeep (by decide)
  have see94 : reg u94 .x5 = rowAt .linuxRV a.b j := by
    change u94.regs.get? .x5 = some (rowAt .linuxRV a.b j) at index94
    simp [reg,index94]
  have grant94 : canRead a.b (rowAt .linuxRV a.b j + 2) 2 :=
    ⟨.inr (.inl rfl),right.aligned,.inr (.inr right.stack)⟩
  obtain ⟨r94,p95⟩ := one_load2 e p94 (by decide) (src := 5) (dst := 7)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ index94 2 rfl (rowAt .linuxRV a.b j + 2)
    rfl grant94 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have val94 : (mappedBytes (mapping a u94) (rowAt .linuxRV a.b j + 2) 2).zeroExtend 64 = BitVec.ofNat 64 len :=
    readCell (s := u94) e right size
  rw [val94] at r94 p95
  let u95 := regStep load.actualEntry 256 u94 7 (BitVec.ofNat 64 len)
  change At (a := a) load u95 260 at p95
  have idx : HasWord u95 5 (rowAt .linuxRV a.b j) :=
    (c.index.regKeep (by decide)).regKeep (by decide)
  obtain ⟨r95,p96⟩ := one_addi e p95 (by decide) (src := 5) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ idx 4 rfl
  let u96 := regStep load.actualEntry 260 u95 5 (rowAt .linuxRV a.b j + 4)
  change At (a := a) load u96 262 at p96
  have path := r93.append (r94.append r95)
  simp only [observe,e.width,List.cons_append,List.nil_append,see93,see94] at path
  have saved : Kept s u96 := by
    constructor <;> intro v hv <;> exact (((hv).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have live := saved.live (pc := 262) h (by rw [e.link.current];exact p96.pc)
    (h.frame.mem p96.frame rfl) h.bank
  have held := look.keep saved live
  refine ⟨u96,?_,rfl,⟨held,?_⟩,?_,?_⟩
  · unfold rowLog;rw [e.link.current];exact path
  · rw [←rowNext];exact word_set (validReg _ (by decide)) _
  · exact ((word_set (n := 6) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)
  · exact (word_set (n := 7) (validReg _ (by decide)) _).regKeep (by decide)

end Quic.CertExts.RISCV64
