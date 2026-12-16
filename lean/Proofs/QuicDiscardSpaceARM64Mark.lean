import Proofs.QuicDiscardSpaceWord
import Proofs.QuicDiscardSpaceARM64Already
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



structure RecordsStart (a : Invocation os) (s : State) : Prop extends Launched a .records s where
  base : reg s 27 = (buffers a).state
  connPtr : reg s 19 = connection a
  ptr : reg s 21 = pn a
  state : reg s 0 = (buffers a).state
  request : reg s 1 = (buffers a).request
  marked : View (buffers a) (arena a s) (mark (arena a a.initial) (req a))

def markTrace (p : Buffers) (v : Address) : List Event :=
  [⟨p.entry + 76,4,[]⟩,⟨p.entry + 80,4,[(.write,v,8)]⟩,⟨p.entry + 84,4,[]⟩,⟨p.entry + 88,4,[]⟩]

theorem records_start (e : Loaded l a)
    (h : Pointed a s 76) :
    ∃ t, Steps (buffers a).entry (markTrace (buffers a) (pn a) ++ [callEvent (buffers a) .records]) s t ∧
      RecordsStart a t := by
  let p := buffers a

  let u := scalar s 19
  let v := scalar u 20
  let w := scalar v 21
  let t := scalar w 22
  have p1 : u.pc = p.entry + 80 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have p2 : v.pc = p.entry + 84 := by
    change u.pc + 4 = _
    rw [p1,BitVec.add_assoc];rfl
  have p3 : w.pc = p.entry + 88 := by
    change v.pc + 4 = _
    rw [p2,BitVec.add_assoc];rfl
  have atCall : AtSite a t (callOffset .records) := by
    change w.pc + 4 = p.entry + 92
    rw [p3,BitVec.add_assoc];rfl
  have ptr : reg u 21 = pn a := h.ptr
  have grant : Grant u 20 := by
    change s.mem.canWrite (reg u 21) 8 = true
    rw [ptr,h.writes.writeable]
    exact e.writable _ _ (.inl ((flag_field a).area e.geometry))
  have mem : t.mem = s.mem.write64 (pn a) 4 := by
    change s.mem.write64 (reg u 21) 4 = _
    rw [ptr]
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (((s.regs.write 9 4).write 0 (reg s 27)).write 1 (reg s 20)).read j = _
    have n9 : j ≠ 9#5 := by bv_omega
    have n1 : j ≠ 1#5 := by bv_omega
    have n0 : j ≠ 0#5 := by bv_omega
    simp [RegFile.read,RegFile.write,n9,n1,n0]
  obtain ⟨c,view⟩ := Control.store h.toControl e h.view (flag_field a) 4 mem h.running h.sp fixed
  rw [mark_bytes] at view
  have path := scalarStep (s := s) ⟨19,by decide⟩ (h.image e) h.running h.pc trivial
    (scalarStep (s := u) ⟨20,by decide⟩ (h.image e) h.running p1 grant
      (scalarStep (s := v) ⟨21,by decide⟩ (c.image e) h.running p2 trivial
        (scalarStep (s := w) ⟨22,by decide⟩ (c.image e) h.running p3 trivial (.stop t))))
  have run : Steps p.entry (markTrace p (pn a)) s t := by
    simpa only [markTrace,observe,ptr] using path
  obtain ⟨call,entered,stack⟩ := launch_site e c .records atCall
  exact ⟨_,run.append call,entered,h.base,h.connPtr,h.ptr,h.base,h.request,stack.trans view⟩

end Quic.DiscardSpace.Machine.ARM64
