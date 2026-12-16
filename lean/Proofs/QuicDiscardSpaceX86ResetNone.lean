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



theorem reset5 (e : Loaded l a) {m : Bytes} (h : ResetAt a s 190 m) :
    ∃ t, Steps (buffers a).entry [⟨addr (buffers a).entry 190,9,[(.write,pn a + 48,8)]⟩] s t ∧
      ResetAt a t 199 (DropSpaceRecords.writeWord m (DiscardSpace.space (req a) + 48) noneWord) := by
  let p := buffers a
  have field : Field p (pn a + 48) (DiscardSpace.space (req a) + 48) := pn_field a 48 (by decide) (by decide)
  let t := scalar p.entry s 190
  have mem : t.mem = s.mem.writeSize .q (pn a + 48) (-1) := by
    change s.mem.writeSize .q (s.regs.r12 + 48) (-1) = _
    rw [h.ptr]
  obtain ⟨c,view⟩ := Control.store h.toControl e h.view field (-1) mem h.running h.sp h.fixed
  rw [word_bytes] at view
  have code := canonical_code e
  have path := scalarStep (s := s) 190 (by decide) (h.image e) h.pc h.running code
      (fun bad => False.elim ((by decide : 190 ≠ 257) bad)) (.stop t)
  refine ⟨t,?_,c,rfl,h.base,h.connPtr,h.ptr,view⟩
  simpa only [observe,h.ptr] using path

theorem reset6 (e : Loaded l a) {m : Bytes} (h : ResetAt a s 199 m) :
    ∃ t, Steps (buffers a).entry [⟨addr (buffers a).entry 199,9,[(.write,pn a + 56,8)]⟩] s t ∧
      ResetAt a t 208 (DropSpaceRecords.writeWord m (DiscardSpace.space (req a) + 56) noneWord) := by
  let p := buffers a
  have field : Field p (pn a + 56) (DiscardSpace.space (req a) + 56) := pn_field a 56 (by decide) (by decide)
  let t := scalar p.entry s 199
  have mem : t.mem = s.mem.writeSize .q (pn a + 56) (-1) := by
    change s.mem.writeSize .q (s.regs.r12 + 56) (-1) = _
    rw [h.ptr]
  obtain ⟨c,view⟩ := Control.store h.toControl e h.view field (-1) mem h.running h.sp h.fixed
  rw [word_bytes] at view
  have code := canonical_code e
  have path := scalarStep (s := s) 199 (by decide) (h.image e) h.pc h.running code
      (fun bad => False.elim ((by decide : 199 ≠ 257) bad)) (.stop t)
  refine ⟨t,?_,c,rfl,h.base,h.connPtr,h.ptr,view⟩
  simpa only [observe,h.ptr] using path

theorem reset7 (e : Loaded l a) {m : Bytes} (h : ResetAt a s 208 m) :
    ∃ t, Steps (buffers a).entry [⟨addr (buffers a).entry 208,9,[(.write,pn a + 64,8)]⟩] s t ∧
      ResetAt a t 217 (DropSpaceRecords.writeWord m (DiscardSpace.space (req a) + 64) noneWord) := by
  let p := buffers a
  have field : Field p (pn a + 64) (DiscardSpace.space (req a) + 64) := pn_field a 64 (by decide) (by decide)
  let t := scalar p.entry s 208
  have mem : t.mem = s.mem.writeSize .q (pn a + 64) (-1) := by
    change s.mem.writeSize .q (s.regs.r12 + 64) (-1) = _
    rw [h.ptr]
  obtain ⟨c,view⟩ := Control.store h.toControl e h.view field (-1) mem h.running h.sp h.fixed
  rw [word_bytes] at view
  have code := canonical_code e
  have path := scalarStep (s := s) 208 (by decide) (h.image e) h.pc h.running code
      (fun bad => False.elim ((by decide : 208 ≠ 257) bad)) (.stop t)
  refine ⟨t,?_,c,rfl,h.base,h.connPtr,h.ptr,view⟩
  simpa only [observe,h.ptr] using path

end Quic.DiscardSpace.Machine.X86_64
