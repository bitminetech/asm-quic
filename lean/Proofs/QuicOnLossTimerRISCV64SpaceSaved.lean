import Proofs.QuicOnLossTimerRISCV64SpaceEvidence
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : Lookup} {x : Address}

def Saved (a : Invocation) (m : Bytes) := Spill (saveBase a.b) (saved a) m

def Local (a : Invocation) (v : Address) :=
  (frameBase a.b).toNat+112 ≤ v.toNat

theorem localInput (e : Loaded load a) : Local a (a.b.pnInput .linuxRV) := by
  unfold Local
  rw [frame_eq _,e.geometry.pn_input_nat,show workOffset .linuxRV = 112 by rfl]
  omega

theorem localOutput (e : Loaded load a) : Local a (a.b.pnOutput .linuxRV) := by
  unfold Local
  rw [frame_eq _,e.geometry.pn_output_nat,show workOffset .linuxRV = 112 by rfl]
  omega

theorem Saved.store {m : Bytes} (h : Saved a m) (e : Loaded load a)
    {v : Address} (allowed : Local a v) (w : Address) : Saved a (written m v w) := by
  apply Spill.keep h
  intro i hi
  apply wordPreserved
  rw [save_address e i hi]
  unfold saveBase buffers
  unfold Local at allowed
  change i < 10 at hi
  omega

theorem SpaceEvidence.fixed (ev : SpaceEvidence a k x s t) (e : Loaded load a)
    (h : SpaceStart a k x s) : CallFrame a t := by
  have fixed := h.framed.1
  constructor
  · intro r outside
    have same := ev.keeps r (by intro eq;subst r;apply outside;simp [duringCall,volatileReg,ScratchRegister])
      (by intro eq;subst r;apply outside;simp [duringCall,volatileReg,ScratchRegister])
      (by intro eq;subst r;apply outside;simp [duringCall,volatileReg,ScratchRegister])
      (by intro eq;subst r;apply outside;simp [duringCall,volatileReg,ScratchRegister])
    exact (fixed.regs r outside).trans same.symm
  · intro i hi
    rw [ev.mem]
    exact (fixed.ram _ hi).trans ((patch_frame e s _ 8 (Space.Registered.result x) (outputScope e)).2 _ hi)
  · intro i hi
    rw [ev.mem]
    exact (patch_frame e s _ 8 (Space.Registered.result x) (outputScope e)).retains i (fixed.retains i hi)
  · apply fixed.present.transport
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl <;> exact (ev.keeps _ (by decide) (by decide) (by decide) (by decide)).symm

theorem SpaceEvidence.write (ev : SpaceEvidence a k x s t) (e : Loaded load a)
    (h : SpaceStart a k x s) :
    Framed a t ∧ bytes a t = written (bytes a s) (a.b.pnOutput .linuxRV) (Space.Registered.result x) := by
  have eq : bytes a t = written (bytes a s) (a.b.pnOutput .linuxRV) (Space.Registered.result x) := by
    have wr := store_bytes (s := s) e e.geometry.pnOutput.fit (outputScope e) (Space.Registered.result x)
    exact (bytes_mem_congr (a := a) ev.mem).trans wr
  exact ⟨h.framed.word (ev.fixed e h) (outputScope e) eq,eq⟩

theorem SpaceEvidence.restore (ev : SpaceEvidence a k x s t) (e : Loaded load a)
    (h : SpaceStart a k x s) (bank : Saved a (bytes a s))
    (view : View a.b (bytes a s) (original a)) :
    Framed a t ∧ Saved a (bytes a t) ∧ View a.b (bytes a t) (original a) ∧
      wordAt (bytes a t) (a.b.pnOutput .linuxRV) = Space.Registered.result x := by
  obtain ⟨f,eq⟩ := ev.write e h
  rw [eq]
  exact ⟨f,bank.store e (localOutput e) _,view.stack e.geometry e.geometry.pnOutput.read _,wordWritten _ _ _⟩

end Quic.OnLossTimer.RISCV64
