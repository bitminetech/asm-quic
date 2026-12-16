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



theorem reset0 (e : Loaded l a) {m : Bytes} (h : ResetAt a s 133 m) :
    ∃ t, Steps (buffers a).entry [⟨addr (buffers a).entry 133,12,[(.write,pn a + 368,8)]⟩] s t ∧
      ResetAt a t 145 (DropSpaceRecords.writeWord m (DiscardSpace.space (req a) + 368) 0) := by
  let p := buffers a
  have field : Field p (pn a + 368) (DiscardSpace.space (req a) + 368) := pn_field a 368 (by decide) (by decide)
  let t := scalar p.entry s 133
  have mem : t.mem = s.mem.writeSize .q (pn a + 368) 0 := by
    change s.mem.writeSize .q (s.regs.r12 + 368) 0 = _
    rw [h.ptr]
  obtain ⟨c,view⟩ := Control.store h.toControl e h.view field 0 mem h.running h.sp h.fixed
  rw [word_bytes] at view
  have code := canonical_code e
  have path := scalarStep (s := s) 133 (by decide) (h.image e) h.pc h.running code
      (fun bad => False.elim ((by decide : 133 ≠ 257) bad)) (.stop t)
  refine ⟨t,?_,c,rfl,h.base,h.connPtr,h.ptr,view⟩
  simpa only [observe,h.ptr] using path

theorem reset1 (e : Loaded l a) {m : Bytes} (h : ResetAt a s 145 m) :
    ∃ t, Steps (buffers a).entry [⟨addr (buffers a).entry 145,12,[(.write,pn a + 392,8)]⟩] s t ∧
      ResetAt a t 157 (DropSpaceRecords.writeWord m (DiscardSpace.space (req a) + 392) 0) := by
  let p := buffers a
  have field : Field p (pn a + 392) (DiscardSpace.space (req a) + 392) := pn_field a 392 (by decide) (by decide)
  let t := scalar p.entry s 145
  have mem : t.mem = s.mem.writeSize .q (pn a + 392) 0 := by
    change s.mem.writeSize .q (s.regs.r12 + 392) 0 = _
    rw [h.ptr]
  obtain ⟨c,view⟩ := Control.store h.toControl e h.view field 0 mem h.running h.sp h.fixed
  rw [word_bytes] at view
  have code := canonical_code e
  have path := scalarStep (s := s) 145 (by decide) (h.image e) h.pc h.running code
      (fun bad => False.elim ((by decide : 145 ≠ 257) bad)) (.stop t)
  refine ⟨t,?_,c,rfl,h.base,h.connPtr,h.ptr,view⟩
  simpa only [observe,h.ptr] using path

theorem reset2 (e : Loaded l a) {m : Bytes} (h : ResetAt a s 157 m) :
    ∃ t, Steps (buffers a).entry [⟨addr (buffers a).entry 157,12,[(.write,pn a + 376,8)]⟩] s t ∧
      ResetAt a t 169 (DropSpaceRecords.writeWord m (DiscardSpace.space (req a) + 376) 0) := by
  let p := buffers a
  have field : Field p (pn a + 376) (DiscardSpace.space (req a) + 376) := pn_field a 376 (by decide) (by decide)
  let t := scalar p.entry s 157
  have mem : t.mem = s.mem.writeSize .q (pn a + 376) 0 := by
    change s.mem.writeSize .q (s.regs.r12 + 376) 0 = _
    rw [h.ptr]
  obtain ⟨c,view⟩ := Control.store h.toControl e h.view field 0 mem h.running h.sp h.fixed
  rw [word_bytes] at view
  have code := canonical_code e
  have path := scalarStep (s := s) 157 (by decide) (h.image e) h.pc h.running code
      (fun bad => False.elim ((by decide : 157 ≠ 257) bad)) (.stop t)
  refine ⟨t,?_,c,rfl,h.base,h.connPtr,h.ptr,view⟩
  simpa only [observe,h.ptr] using path

theorem reset3 (e : Loaded l a) {m : Bytes} (h : ResetAt a s 169 m) :
    ∃ t, Steps (buffers a).entry [⟨addr (buffers a).entry 169,12,[(.write,pn a + 384,8)]⟩] s t ∧
      ResetAt a t 181 (DropSpaceRecords.writeWord m (DiscardSpace.space (req a) + 384) 0) := by
  let p := buffers a
  have field : Field p (pn a + 384) (DiscardSpace.space (req a) + 384) := pn_field a 384 (by decide) (by decide)
  let t := scalar p.entry s 169
  have mem : t.mem = s.mem.writeSize .q (pn a + 384) 0 := by
    change s.mem.writeSize .q (s.regs.r12 + 384) 0 = _
    rw [h.ptr]
  obtain ⟨c,view⟩ := Control.store h.toControl e h.view field 0 mem h.running h.sp h.fixed
  rw [word_bytes] at view
  have code := canonical_code e
  have path := scalarStep (s := s) 169 (by decide) (h.image e) h.pc h.running code
      (fun bad => False.elim ((by decide : 169 ≠ 257) bad)) (.stop t)
  refine ⟨t,?_,c,rfl,h.base,h.connPtr,h.ptr,view⟩
  simpa only [observe,h.ptr] using path

theorem reset4 (e : Loaded l a) {m : Bytes} (h : ResetAt a s 181 m) :
    ∃ t, Steps (buffers a).entry [⟨addr (buffers a).entry 181,9,[(.write,pn a + 40,8)]⟩] s t ∧
      ResetAt a t 190 (DropSpaceRecords.writeWord m (DiscardSpace.space (req a) + 40) 0) := by
  let p := buffers a
  have field : Field p (pn a + 40) (DiscardSpace.space (req a) + 40) := pn_field a 40 (by decide) (by decide)
  let t := scalar p.entry s 181
  have mem : t.mem = s.mem.writeSize .q (pn a + 40) 0 := by
    change s.mem.writeSize .q (s.regs.r12 + 40) 0 = _
    rw [h.ptr]
  obtain ⟨c,view⟩ := Control.store h.toControl e h.view field 0 mem h.running h.sp h.fixed
  rw [word_bytes] at view
  have code := canonical_code e
  have path := scalarStep (s := s) 181 (by decide) (h.image e) h.pc h.running code
      (fun bad => False.elim ((by decide : 181 ≠ 257) bad)) (.stop t)
  refine ⟨t,?_,c,rfl,h.base,h.connPtr,h.ptr,view⟩
  simpa only [observe,h.ptr] using path

end Quic.DiscardSpace.Machine.X86_64
