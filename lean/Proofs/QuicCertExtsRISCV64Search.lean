import Proofs.QuicCertExtsRISCV64Halfword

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



structure SavedKey (a : Invocation) (s : RAMMachine) (pc : Nat) (d : Target) : Prop where
  measured : Measured a s pc d.pos d.width d.stop d.count
  packedWord : HasWord s 26 (d.suffix)

structure Lookup (a : Invocation) (s : RAMMachine) (pc : Nat) (d : Target) : Prop where
  key : SavedKey a s pc d

structure Searching (a : Invocation) (s : RAMMachine) (pc : Nat) (d : Target) (j : Nat) : Prop where
  lookup : Lookup a s pc d
  index : HasWord s 5 (rowAt .linuxRV a.b j)

variable {d : Target} {j old len k : Nat} {x y : UInt8}

theorem Lookup.keep {off pc : Nat} (c : Lookup a s off d) (save : Kept s t)
    (live : Live a t pc) : Lookup a t pc d :=
  ⟨⟨⟨save.ready c.key.measured.ready live,save.limit _ c.key.measured.limit,
    save.oid _ c.key.measured.first,save.width _ c.key.measured.widthWord⟩,
    save.packed _ c.key.packedWord⟩⟩

def startRowsLog (b : Buffers) : List Event :=
  [⟨b.entry + 244,4,[]⟩]

theorem startRowsScope (e : Loaded load a) :
    Scoped .linuxRV a.b (startRowsLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 244) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem startRows (e : Loaded load a)
    (c : Scanned a s d.pos d.width d.stop d.count d.suffix) :
    ∃ t, Runs a (startRowsLog a.b) s t ∧ Work .linuxRV a.b (bytes a s) (bytes a t) ∧
      Searching a t 248 d 0 := by
  obtain ⟨prev,scan⟩ := c
  have h := scan.measured.ready.active
  have p91 : At (a := a) load s 244 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have lhs91 : HasWord s 2 (frameBase a.b) := h.stack
  obtain ⟨r91,p92⟩ := one_addi e p91 (by decide) (src := 2) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs91 (208) rfl
  let u92 := regStep load.actualEntry 244 s 5 (frameBase a.b + 208)
  change At (a := a) load u92 248 at p92
  have path := r91
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have save : Kept s u92 := by
    constructor <;> intro v hv <;> exact hv.regKeep (by decide)
  have live := save.live (pc := 248) h (by rw [e.link.current];exact p92.pc)
    (h.frame.mem p92.frame rfl) h.bank
  have prior : Lookup a s 244 d := ⟨⟨scan.measured,scan.packedWord⟩⟩
  refine ⟨u92,?_,ChangedWithin.refl _ _ _,prior.keep save live,?_⟩
  · unfold startRowsLog;rw [e.link.current];exact path
  · unfold rowAt
    rw [←slotAt]
    exact word_set (validReg _ (by decide)) _

end Quic.CertExts.RISCV64
