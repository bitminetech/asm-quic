import Proofs.QuicRefAckedX86Locate
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

theorem tag_byte (e : Loaded l a)
    (m : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem) :
    bytes s.mem (frameRef a).toNat = tag a := by
  rw [ref_nat e]
  have fit := ref_fit a
  exact keep_state m e.geometry.stateValid (fun v h w => e.geometry.stateApart v h (stack_in w)) _ (by omega)

theorem tag_read (e : Loaded l a)
    (m : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem) :
    s.mem.read (frameRef a) = (tag a).toBitVec := by
  rw [← tag_byte e m,bytes_address]

end Quic.RefAcked.X86_64
