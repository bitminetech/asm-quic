import Proofs.QuicConfirmX86FreeSetup
import Proofs.QuicConfirmX86Finish
import Proofs.QuicDiscardSpaceWord

namespace Quic.Confirm.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.Confirm.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

open Quic.HeapFree.X86_64 (ambient)

variable {os : OS} {a : Invocation os} {l : Load os.profile} {d : Children l} {s t : Cpu}

set_option maxHeartbeats 540000

def clearTrace (a : Invocation os) : List Event :=
  let p := buffers a
  [⟨addr p.entry 69,11,[(.write,connection a+2032,8)]⟩] ++ finishTrace p

theorem clear_run (e : Loaded l a) (h : FreeReturn a s) :
    ∃ u, Steps (buffers a).entry (clearTrace a) s u ∧ Returned a u ∧
      View (buffers a) (arena a u) (DropSpaceRecords.writeWord (arena a s) (index a+2032) 0) := by
  let p := buffers a
  have field := tlsField a
  have image := h.image e
  let t := scalar p.entry s 69
  have code := canonical_code e
  have mem : t.mem = s.mem.writeSize .q (connection a+2032) 0 := by
    change s.mem.writeSize .q (s.regs.rbx+2032) 0 = _
    rw [h.connPtr]
  have path := scalarStep (s := s) 69 (by decide) image h.pc h.running code (fun bad => False.elim ((by decide : 69 ≠ 88) bad))
    (.stop t)
  obtain ⟨ctrl,view⟩ := Control.store (orig := arena a s) h.toControl e (fun _ _ => rfl) field 0 mem
    h.running h.sp h.fixed
  obtain ⟨u,tail,ret,same⟩ := finish_run e ctrl rfl
  refine ⟨u,?_,ret,?_⟩
  · simpa only [clearTrace,observe,h.connPtr] using path.append tail
  unfold arena
  rw [same]
  rw [DiscardSpace.Registered.word_bytes] at view
  exact view

end Quic.Confirm.Machine.X86_64
