import Proofs.QuicDerTimeRISCV64Retain

noncomputable section
namespace Quic.DerTime.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.RISCV64.WordRAM

def digitLog (b : Buffers) (x : Input) (n i : Nat) : Observation :=
  .digits (Quic.DerDigits.RISCV64.trace (fieldKey .linuxRV b i (piece x n i)))

structure Resumed (a : Invocation) (s t : RAMMachine) (n i : Nat) : Prop where
  frame : Framed a t
  bank : Bank a (bytes a t)
  parsed : Parsed .linuxRV a.b a.input n (i+1) (bytes a t)
  pc : t.regs.get? .PC = some (a.b.resume .linuxRV)
  kept : ControlsAgree s t

theorem runDigits (e : Loaded load a) {n i : Nat} (shape : Shape a.input n) (hi : i < 6)
    (f : Framed a s) (bank : Bank a (bytes a s))
    (prior : Parsed .linuxRV a.b a.input n i (bytes a s))
    (stage : Staged a s i (piece a.input n i)) :
    ∃ t, Route engine .linuxRV a.b (children a.callee) [digitLog a.b a.input n i] s t ∧
      Resumed a s t n i := by
  obtain ⟨key,loaded⟩ := stagedEntry e hi (shape.fits hi) stage
  obtain ⟨t,path,pc,_,frame,mem⟩ := applyDigits a.callee a.b (guest a s i) stage.pc loaded _ key
  rw [e.link.resume] at pc
  let dest := a.b.field .linuxRV i
  let v := value a.input n i
  have write := outputGrant e.geometry hi
  have ram : t.mem = (patch s (a.physical dest) 8 v).mem := mem
  have retain : RetainsRAM s t := by
    intro j hj
    rw [ram]
    exact (patch_frame e s dest 8 v write).retains j hj
  have resident : ResidentFrame a.footprint s t :=
    ⟨frame.1,fun j hj => frame.2 j (.inl hj),retain⟩
  have bytesEq : bytes a t = written (bytes a s) dest v := by
    have eq : bytes a t = bytes a (patch s (a.physical dest) 8 v) := by
      funext j
      unfold bytes mappedBytesView mappedRead
      rw [ram]
    rw [eq]
    exact store_bytes (s := s) e (subvalid e.geometry.stack (e.geometry.fieldInside hi)) write v
  have post := f.word (f.1.trans resident) write bytesEq
  refine ⟨t,path,post,?_,?_,pc,frame.1⟩
  · rw [bytesEq]
    exact bank_update e bank (LocalChange.result e.geometry hi _)
  · rw [bytesEq]
    exact prior.next e.geometry hi

end Quic.DerTime.RISCV64
