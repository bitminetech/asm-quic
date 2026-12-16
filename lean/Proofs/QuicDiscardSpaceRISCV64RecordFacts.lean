import Proofs.QuicDiscardSpaceMirrors
import Expected.QuicDropSpaceRecordsRISCV64Baseline
import Proofs.QuicDiscardSpaceRISCV64Mark
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



variable {d : Children l}
open Quic.DropSpaceRecords.Registered (Mirrors)

theorem bytes_address (a : Invocation) (s : RAMMachine) (v : Address) :
    bytes a s v.toNat = UInt8.ofBitVec (mappedRead a.physical s v) := by
  unfold bytes mappedBytesView
  rw [if_pos v.isLt,BitVec.ofNat_toNat]
  rfl

theorem RecordsStart.kept (h : RecordsStart a s) :
    ∀ v, ¬ mutable .linuxRV (buffers a) v → (mappedRead a.physical s) v = (mappedRead a.physical a.initial) v := by

  intro v out
  have b := h.writes v out
  rw [bytes_address,bytes_address] at b
  exact congrArg UInt8.toBitVec b

theorem RecordsStart.placed (h : RecordsStart a s) (e : Loaded l a)
    (code : RecordImage (buffers a) d (mappedRead a.physical a.initial) (fun _ => True)) :
    DropSpaceRecords.Registered.Loaded .linuxRV (recordBuffers (buffers a) d)
      (d.load .records) (mappedRead a.physical s) (recordLoan (buffers a) d (fun _ => True)) :=
  record_loaded e.geometry code h.kept

theorem RecordsStart.node (h : RecordsStart a s) (e : Loaded l a) :
    Mirrors (mappedRead a.physical s) (buffers a).ram (mark (arena a a.initial) (req a)) :=
  mirror_arena e.geometry (bytes_address a s) h.marked

theorem RecordsStart.input (h : RecordsStart a s) (e : Loaded l a) :
    Mirrors (mappedRead a.physical s) (buffers a).input (requestBytes (bytes a a.initial) (buffers a)) :=
  mirror_request e.geometry (bytes_address a a.initial) h.kept

theorem record_align (e : Loaded l a) :
    ((buffers a).childSP .linuxRV).toNat % 16 = 0 := by
  have g := e.geometry
  have al := g.frame_align e.stackAligned
  have eq := g.child_nat
  have size : (Quic.Put24.Contract.Profile.linuxRV).stack = 0 := rfl
  rw [size] at eq
  omega

end Quic.DiscardSpace.Machine.RISCV64
