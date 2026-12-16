import Proofs.QuicDiscardSpaceWord
import Proofs.QuicDiscardSpaceX86Already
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



structure RecordsStart (a : Invocation os) (s : Cpu) : Prop extends Launched a .records s where
  base : s.regs.r15 = (buffers a).state
  connPtr : s.regs.rbx = connection a
  ptr : s.regs.r12 = pn a
  state : s.regs.rdi = (buffers a).state
  request : s.regs.rsi = (buffers a).request
  marked : View (buffers a) (arena a s) (mark (arena a a.initial) (req a))

def markTrace (p : Buffers) (v : Address) : List Event :=
  [⟨addr p.entry 62,8,[(.write,v,8)]⟩,⟨addr p.entry 70,3,[]⟩,⟨addr p.entry 73,3,[]⟩]

theorem records_start (e : Loaded l a) (targets : ∀ k, canonical (childEntry (buffers a) k) = true)
    (h : Pointed a s 62) :
    ∃ t, Steps (buffers a).entry (markTrace (buffers a) (pn a) ++ [callEvent (buffers a) .records]) s t ∧
      RecordsStart a t := by
  let p := buffers a

  let u := scalar p.entry s 62
  let v := scalar p.entry u 70
  let t := scalar p.entry v 73
  have mem : u.mem = s.mem.writeSize .q (pn a) 4 := by
    change s.mem.writeSize .q s.regs.r12 4 = _
    rw [h.ptr]
  obtain ⟨c,view⟩ := Control.store h.toControl e h.view (flag_field a) 4 mem h.running h.sp h.fixed
  rw [mark_bytes] at view
  have image := c.image e
  have code := canonical_code e
  have path := scalarStep (s := s) 62 (by decide) (h.image e) h.pc h.running code
      (fun bad => False.elim ((by decide : 62 ≠ 257) bad)) (scalarStep (s := u) 70 (by decide) image rfl h.running code
      (fun bad => False.elim ((by decide : 70 ≠ 257) bad)) (scalarStep (s := v) 73 (by decide) image rfl h.running code
      (fun bad => False.elim ((by decide : 73 ≠ 257) bad)) (.stop t)))
  have run : Steps p.entry (markTrace p (pn a)) s t := by
    simpa only [markTrace,observe,h.ptr] using path
  have ctl : Control a t := ⟨c.running,c.sp,c.fixed,c.saved,c.writes⟩
  obtain ⟨call,entered,stack⟩ := launch_site e targets ctl .records rfl
  exact ⟨_,run.append call,entered,h.base,h.connPtr,h.ptr,h.base,h.request,stack.trans view⟩

end Quic.DiscardSpace.Machine.X86_64
