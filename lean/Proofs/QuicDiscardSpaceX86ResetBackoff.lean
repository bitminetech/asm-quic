import Proofs.QuicDiscardSpaceX86Reset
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
set_option maxHeartbeats 480000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)



theorem reset8 (e : Loaded l a) {m : Bytes} (h : ResetAt a s 217 m) :
    ∃ t, Steps (buffers a).entry [⟨addr (buffers a).entry 217,11,[(.write,connection a + 2296,8)]⟩] s t ∧
      ResetAt a t 228 (DropSpaceRecords.writeWord m ((req a).connection + 2296) 0) := by
  let p := buffers a
  have field : Field p (connection a + 2296) ((req a).connection + 2296) := pto_field a
  let t := scalar p.entry s 217
  have mem : t.mem = s.mem.writeSize .q (connection a + 2296) 0 := by
    change s.mem.writeSize .q (s.regs.rbx + 2296) 0 = _
    rw [h.connPtr]
  obtain ⟨c,view⟩ := Control.store h.toControl e h.view field 0 mem h.running h.sp h.fixed
  rw [word_bytes] at view
  have code := canonical_code e
  have path := scalarStep (s := s) 217 (by decide) (h.image e) h.pc h.running code
      (fun bad => False.elim ((by decide : 217 ≠ 257) bad)) (.stop t)
  refine ⟨t,?_,c,rfl,h.base,h.connPtr,h.ptr,view⟩
  simpa only [observe,h.connPtr] using path

end Quic.DiscardSpace.Machine.X86_64
