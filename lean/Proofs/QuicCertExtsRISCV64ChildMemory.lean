import Proofs.QuicCertExtsRISCV64PolicyStage
import Proofs.QuicCertExtsRISCV64Stage
import Proofs.QuicCertExtsEffects
import Proofs.QuicCertExtsRISCV64Retain
import Expected.QuicCertExtsRISCV64Machine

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


open Quic.RISCV64.WordRAM

theorem childPatch (e : Loaded load a) (f : Framed a s) {v : Address}
    (ok : canWrite a.b v 8) (w : Address) :
    Framed a (patchWord s (a.physical v) w) ∧
      bytes a (patchWord s (a.physical v) w) = written (bytes a s) v w := by
  have fit : v.toNat + 8 ≤ 2^64 :=
    ok.2.2.elim (fun x => subvalid e.geometry.answer x) (fun x => subvalid e.geometry.scratch x)
  have b := store_bytes (s := s) e fit ok w
  exact ⟨f.word (f.1.trans (patch_frame e s v 8 w ok)) ok b,b⟩

theorem childEnd (f : Framed a s) (after : Framed a t) {u : RAMMachine}
    (regs : ControlsAgree s u) (mem : u.mem = t.mem) :
    Framed a u ∧ bytes a u = bytes a t := by
  have frame : CallFrame a u :=
    ⟨fun r hr => (f.1.regs r hr).trans (regs r (fun bad => hr (.inl (.inl bad)))),
      fun i hi => by rw [mem]; exact after.1.ram i hi,
      fun i hi => by rw [mem]; exact after.1.retains i hi⟩
  exact ⟨after.mem frame mem.symm,bytes_mem_congr mem⟩

theorem derMemory (e : Loaded load a) (f : Framed a s) {j : Site} {i : Nat} {bs : List UInt8}
    (regs : ControlsAgree s t) (mem : t.mem = Quic.DerNext.RISCV64.specMemory (derKey .linuxRV a.b j i bs) (guest a s)) :
    Framed a t ∧ bytes a t =
      derEffect .linuxRV a.b (bytes a s) (DerNext.results (derKey .linuxRV a.b j i bs)).2 := by
  unfold Quic.DerNext.RISCV64.specMemory at mem
  cases value : (DerNext.results (derKey .linuxRV a.b j i bs)).2 with
  | none =>
    rw [value] at mem
    exact childEnd f f regs mem
  | some v =>
    obtain ⟨tag,start,stop⟩ := v
    rw [value] at mem
    dsimp only [derKey] at mem
    dsimp only [guest] at mem
    rw [Buffers.slotAdd,Buffers.slotAdd] at mem
    have ok0 : canWrite a.b (a.b.slot .linuxRV 16) 8 := by
      have grant := derWord (a := a) e.geometry (k := 0) (by decide)
      rw [Buffers.slotAdd] at grant
      exact grant
    obtain ⟨f1,b1⟩ := childPatch e f ok0 tag
    have ok1 : canWrite a.b (a.b.slot .linuxRV 24) 8 := by
      have grant := derWord (a := a) e.geometry (k := 1) (by decide)
      rw [Buffers.slotAdd] at grant
      exact grant
    obtain ⟨f2,b2⟩ := childPatch e f1 ok1 start
    have ok2 : canWrite a.b (a.b.slot .linuxRV 32) 8 := by
      have grant := derWord (a := a) e.geometry (k := 2) (by decide)
      rw [Buffers.slotAdd] at grant
      exact grant
    obtain ⟨f3,b3⟩ := childPatch e f2 ok2 stop
    obtain ⟨after,eq⟩ := childEnd f f3 regs mem
    rw [eq,b3,b2,b1]
    exact ⟨after,rfl⟩

end Quic.CertExts.RISCV64
