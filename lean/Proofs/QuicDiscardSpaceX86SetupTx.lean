import Expected.QuicDiscardSpaceX86FreeEnv
import Proofs.QuicDiscardSpaceFreeLink
import Proofs.QuicDiscardSpaceRelease
import Proofs.QuicHeapFreeX86
import Proofs.QuicDiscardSpaceX86FreePoint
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
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)



variable {d : Children l} {k : BufferKind}
open Quic.HeapAlloc (Heap readLE)

theorem start_tx (e : Loaded l a) (targets : ∀ k, canonical (childEntry (buffers a) k) = true)
    (h : FreePoint a .send s) : ∃ t, HandoffFree a .send s t := by
  let p := buffers a
  let value := handle a .send s
  have field := handle_field a .send

  have pick : s.mem.readSize .q (pn a + 368) = value :=
    prior_word (s := s) (orig := arena a s) (fun _ _ => rfl) e field
  have code := canonical_code e
  let u := scalar p.entry s 81
  let v := scalar p.entry u 89
  let w := scalar p.entry v 94
  let t := scalar p.entry w 99

  have mem : v.mem = putLocal p s.mem 0 value := by
    change s.mem.writeSize .q (s.regs.rsp + 32)
      (s.mem.readSize .q (s.regs.r12 + 368)) = _
    rw [h.sp,h.ptr,pick];rfl
  obtain ⟨c,view,read⟩ := Control.localStore (t := v) (m := arena a s) e h.toControl
    (fun _ _ => rfl) 0 (by decide) value mem h.running h.sp h.fixed
  have path := scalarStep (s := s) 81 (by decide) (h.image e) h.pc h.running code
      (fun bad => False.elim ((by decide : 81 ≠ 257) bad)) (scalarStep (s := u) 89 (by decide) (h.image e) rfl h.running code
      (fun bad => False.elim ((by decide : 89 ≠ 257) bad)) (scalarStep (s := v) 94 (by decide) (c.image e) rfl h.running code
      (fun bad => False.elim ((by decide : 94 ≠ 257) bad)) (scalarStep (s := w) 99 (by decide) (c.image e) rfl h.running code
      (fun bad => False.elim ((by decide : 99 ≠ 257) bad)) (.stop t))))
  have run : Steps p.entry (freeSetup p (pn a) .send) s t := by
    have stp : u.regs.rsp = frame p := h.sp
    simpa only [freeSetup,observe,h.ptr,stp,localWord,slot] using path
  have ctl : Control a t := ⟨c.running,c.sp,c.fixed,c.saved,c.writes⟩
  obtain ⟨call,entered,stack⟩ := launch_site e targets ctl .tx rfl
  refine ⟨_,run.append call,⟨entered,h.base,h.connPtr,h.ptr,h.base,?_⟩,stack.trans view,?_⟩
  · change s.regs.rsp + 32 = _
    rw [h.sp];cases os <;> rfl
  · rw [local_value e]
    exact congrArg BitVec.toNat ((pushed_keep p t.mem (linkPC p .tx) (i := 32) (by decide)).trans read)

end Quic.DiscardSpace.Machine.X86_64
