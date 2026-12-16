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

theorem start_rx (e : Loaded l a) (targets : ∀ k, canonical (childEntry (buffers a) k) = true)
    (h : FreePoint a .receive s) : ∃ t, HandoffFree a .receive s t := by
  let p := buffers a
  let value := handle a .receive s
  have field := handle_field a .receive

  have pick : s.mem.readSize .q (pn a + 392) = value :=
    prior_word (s := s) (orig := arena a s) (fun _ _ => rfl) e field
  have code := canonical_code e
  let u := scalar p.entry s 107
  let v := scalar p.entry u 115
  let w := scalar p.entry v 120
  let t := scalar p.entry w 125

  have mem : v.mem = putLocal p s.mem 0 value := by
    change s.mem.writeSize .q (s.regs.rsp + 32)
      (s.mem.readSize .q (s.regs.r12 + 392)) = _
    rw [h.sp,h.ptr,pick];rfl
  obtain ⟨c,view,read⟩ := Control.localStore (t := v) (m := arena a s) e h.toControl
    (fun _ _ => rfl) 0 (by decide) value mem h.running h.sp h.fixed
  have path := scalarStep (s := s) 107 (by decide) (h.image e) h.pc h.running code
      (fun bad => False.elim ((by decide : 107 ≠ 257) bad)) (scalarStep (s := u) 115 (by decide) (h.image e) rfl h.running code
      (fun bad => False.elim ((by decide : 115 ≠ 257) bad)) (scalarStep (s := v) 120 (by decide) (c.image e) rfl h.running code
      (fun bad => False.elim ((by decide : 120 ≠ 257) bad)) (scalarStep (s := w) 125 (by decide) (c.image e) rfl h.running code
      (fun bad => False.elim ((by decide : 125 ≠ 257) bad)) (.stop t))))
  have run : Steps p.entry (freeSetup p (pn a) .receive) s t := by
    have stp : u.regs.rsp = frame p := h.sp
    simpa only [freeSetup,observe,h.ptr,stp,localWord,slot] using path
  have ctl : Control a t := ⟨c.running,c.sp,c.fixed,c.saved,c.writes⟩
  obtain ⟨call,entered,stack⟩ := launch_site e targets ctl .rx rfl
  refine ⟨_,run.append call,⟨entered,h.base,h.connPtr,h.ptr,h.base,?_⟩,stack.trans view,?_⟩
  · change s.regs.rsp + 32 = _
    rw [h.sp];cases os <;> rfl
  · rw [local_value e]
    exact congrArg BitVec.toNat ((pushed_keep p t.mem (linkPC p .rx) (i := 32) (by decide)).trans read)

end Quic.DiscardSpace.Machine.X86_64
