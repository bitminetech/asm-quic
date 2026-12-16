import Proofs.RISCV64ResidentWord
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostRISCV64Baseline
import Expected.QuicDetectLossRISCV64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64CCAdmission
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {d : Children l} {off : Nat}

theorem threeWrites (e : Loaded l a) {v1 v2 v3 : Address} {i j k : Nat}
    (f1 : Field (buffers a) v1 i) (f2 : Field (buffers a) v2 j) (f3 : Field (buffers a) v3 k)
    (w1 w2 w3 : Address)
    (mem : t.mem = (Quic.RISCV64.WordRAM.patchWord (Quic.RISCV64.WordRAM.patchWord (Quic.RISCV64.WordRAM.patchWord s (a.physical v1) w1) (a.physical v2) w2) (a.physical v3) w3).mem) :
    RetainsRAM s t ∧ (∀ b, a.footprint b → s.mem[b]? = t.mem[b]?) ∧
    MemoryFrame (buffers a).ram.Contains (bytes a s) (bytes a t) ∧
    View (buffers a) (arena a t) (triple (arena a s) i j k w1 w2 w3) := by
  let u : RAMMachine := Quic.RISCV64.WordRAM.patchWord s (a.physical v1) w1
  let v : RAMMachine := Quic.RISCV64.WordRAM.patchWord u (a.physical v2) w2
  have w1eq : bytes a u = written (bytes a s) v1 w1 := written_shift e f1 s w1
  have fr1 : MemoryFrame (buffers a).ram.Contains (bytes a s) (bytes a u) := by
    rw [w1eq]
    exact MemoryFrame.store _ _ _ (f1.area e.geometry)
  have h1 := word_effect (s := s) (t := u) (orig := arena a s) (fun _ _ => rfl) e f1 w1 w1eq
  have w2eq : bytes a v = written (bytes a u) v2 w2 := written_shift e f2 u w2
  have fr2 : MemoryFrame (buffers a).ram.Contains (bytes a u) (bytes a v) := by
    rw [w2eq]
    exact MemoryFrame.store _ _ _ (f2.area e.geometry)
  have h2 := word_effect (s := u) (t := v) h1 e f2 w2 w2eq
  have w3eq : bytes a t = written (bytes a v) v3 w3 := by
    exact (bytes_mem_congr (a := a) (t := Quic.RISCV64.WordRAM.patchWord v (a.physical v3) w3) mem).trans (written_shift e f3 v w3)
  have fr3 : MemoryFrame (buffers a).ram.Contains (bytes a v) (bytes a t) := by
    rw [w3eq]
    exact MemoryFrame.store _ _ _ (f3.area e.geometry)
  have h3 := word_effect (s := v) (t := t) h2 e f3 w3 w3eq
  have retains : RetainsRAM s t := by
    intro b hb
    rw [mem]
    exact (RetainsRAM.patchWordRAM v (a.physical v3) w3) b
      ((RetainsRAM.patchWordRAM u (a.physical v2) w2) b
        ((RetainsRAM.patchWordRAM s (a.physical v1) w1) b hb))
  refine ⟨retains,?_,fr1.trans (fr2.trans fr3),h3⟩
  intro b hb
  rw [mem]
  have safe {x : Address} {j : Nat} (f : Field (buffers a) x j) :
      canWrite (buffers a) x 8 := ⟨by decide,f.aligned e.geometry,.inl (f.area e.geometry)⟩
  exact ((patch_frame e s _ 8 w1 (safe f1)).2 b hb).trans
    (((patch_frame e u _ 8 w2 (safe f2)).2 b hb).trans ((patch_frame e v _ 8 w3 (safe f3)).2 b hb))

end Quic.DetectLoss.Machine.RISCV64
