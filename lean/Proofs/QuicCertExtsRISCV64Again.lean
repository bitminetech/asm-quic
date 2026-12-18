import Proofs.QuicCertExtsResultSlots
import Proofs.QuicCertExtsRISCV64Host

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



variable {d : Target} {i start : Nat} {critical : Bool}

structure Rejoin (a : Invocation) (s : RAMMachine) (d : Target) (i : Nat) : Prop where
  ready : Ready a s 548 i (d.count+1)
  limit : HasWord s 20 (BitVec.ofNat 64 d.stop)


def againLog (b : Buffers) : List Event :=
  [⟨b.entry + 548,4,[]⟩,
   ⟨b.entry + 550,2,[]⟩]

theorem againScope (e : Loaded load a) :
    Scoped .linuxRV a.b (againLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 548) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 550) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem again (e : Loaded load a) (c : Rejoin a s d i) :
    ∃ t, Runs a (againLog a.b) s t ∧ bytes a t = bytes a s ∧
      Ready a t 100 d.stop (d.count+1) := by
  have b := c.ready
  have h := b.active
  have p191 : At (a := a) load s 548 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have rhs191 : HasWord s 20 (BitVec.ofNat 64 d.stop) := c.limit
  obtain ⟨r191,p192⟩ := one_add e p191 (by decide) (lhs := 0) (rhs := 20) (dst := 18)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl rhs191 rfl
  rw [BitVec.zero_add] at r191 p192
  let u192 := regStep load.actualEntry 548 s 18 (BitVec.ofNat 64 d.stop)
  change At (a := a) load u192 550 at p192
  obtain ⟨q,f⟩ := one_jal e p192 (by decide) (dest := 100) (-450) rfl (pc_relative _ _ rfl) (by decide)
  let t := jumpStep load.actualEntry 550 u192 (address load.actualEntry 100)
  have path := r191.append q
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have kept : Kept u192 t := .jump
  refine ⟨t,?_,rfl,⟨?_,h.frame.mem f.frame rfl,kept.sp _ (h.stack.regKeep (by decide)),
    h.bank,kept.out _ (h.out.regKeep (by decide))⟩,kept.base _ (b.base.regKeep (by decide)),
    kept.pos _ (word_set (validReg _ (by decide)) _),kept.stop _ (b.stop.regKeep (by decide)),
    kept.table _ (b.table.regKeep (by decide))⟩
  · unfold againLog;rw [e.link.current];exact path
  · rw [e.link.current];exact f.pc

end Quic.CertExts.RISCV64
