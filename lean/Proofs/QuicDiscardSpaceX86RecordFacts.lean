import Proofs.QuicDiscardSpaceMirrors
import Expected.QuicDropSpaceRecordsX86Baseline
import Proofs.QuicDiscardSpaceX86Mark
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)



variable {d : Children l}
open Quic.DropSpaceRecords.Registered (Mirrors)

theorem RecordsStart.kept (h : RecordsStart a s) :
    ∀ v, ¬ mutable os.profile (buffers a) v → s.mem.read v = a.initial.mem.read v := by
  exact h.writes

theorem RecordsStart.placed (h : RecordsStart a s) (e : Loaded l a)
    (code : RecordImage (buffers a) d a.initial.mem.read a.executable) :
    DropSpaceRecords.Registered.Loaded os.profile (recordBuffers (buffers a) d)
      (d.load .records) s.mem.read (recordLoan (buffers a) d a.executable) :=
  record_loaded e.geometry code h.kept

theorem RecordsStart.node (h : RecordsStart a s) (e : Loaded l a) :
    Mirrors s.mem.read (buffers a).ram (mark (arena a a.initial) (req a)) :=
  mirror_arena e.geometry (bytes_address s.mem) h.marked

theorem RecordsStart.input (h : RecordsStart a s) (e : Loaded l a) :
    Mirrors s.mem.read (buffers a).input (requestBytes (bytes a.initial.mem) (buffers a)) :=
  mirror_request e.geometry (bytes_address a.initial.mem) h.kept

theorem record_align (e : Loaded l a) :
    ((buffers a).childSP os.profile).toNat % 16 = 8 := by
  have g := e.geometry
  have al := g.frame_align (initial_align e)
  have eq := g.child_nat
  have size : os.profile.stack = 8 := by cases os <;> rfl
  rw [size] at eq
  omega

end Quic.DiscardSpace.Machine.X86_64
