import Proofs.QuicDiscardSpaceMirrors
import Expected.QuicDropSpaceRecordsARM64Baseline
import Proofs.QuicDiscardSpaceARM64Mark
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 1900000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}



variable {d : Children l}
open Quic.DropSpaceRecords.Registered (Mirrors)

theorem RecordsStart.kept (h : RecordsStart a s) :
    ∀ v, ¬ mutable os.profile (buffers a) v → s.mem.read8 v = a.initial.mem.read8 v := by
  exact h.writes.outside

theorem RecordsStart.placed (h : RecordsStart a s) (e : Loaded l a)
    (code : RecordImage (buffers a) d a.initial.mem.read8 (fun v => a.initial.mem.canExec v 1 = true)) :
    DropSpaceRecords.Registered.Loaded os.profile (recordBuffers (buffers a) d)
      (d.load .records) s.mem.read8 (recordLoan (buffers a) d (fun v => a.initial.mem.canExec v 1 = true)) :=
  record_loaded e.geometry code h.kept

theorem RecordsStart.node (h : RecordsStart a s) (e : Loaded l a) :
    Mirrors s.mem.read8 (buffers a).ram (mark (arena a a.initial) (req a)) :=
  mirror_arena e.geometry (bytes_address s.mem) h.marked

theorem RecordsStart.input (h : RecordsStart a s) (e : Loaded l a) :
    Mirrors s.mem.read8 (buffers a).input (requestBytes (bytes a.initial.mem) (buffers a)) :=
  mirror_request e.geometry (bytes_address a.initial.mem) h.kept

theorem record_align (e : Loaded l a) :
    ((buffers a).childSP os.profile).toNat % 16 = 0 := by
  have g := e.geometry
  have al := g.frame_align (initial_align e)
  have eq := g.child_nat
  have size : os.profile.stack = 0 := by cases os <;> rfl
  rw [size] at eq
  omega

end Quic.DiscardSpace.Machine.ARM64
