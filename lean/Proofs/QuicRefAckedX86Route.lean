import Proofs.QuicRefAckedX86Compare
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

def routeTrace (p : Buffers) (k : UInt8) : List Event :=
  [⟨addr p.entry 19,3,[]⟩,⟨addr p.entry 22,2,[]⟩] ++
    if k = 2 then [] else [⟨addr p.entry 24,3,[]⟩,⟨addr p.entry 27,2,[]⟩]

theorem route_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Tagged a s) :
    ∃ t, Steps (buffers a).entry (routeTrace (buffers a) (tag a)) s t ∧
      Gate a t ∧ t.rip = addr (buffers a).entry (if tag a = 2 ∨ tag a = 7 then 29 else 115) := by
  let p := buffers a
  let u := scalar p.entry s 19
  let v := scalar p.entry u 22
  have image := h.image e
  have code := canonical_code e
  have flag : u.flags.zf = decide (tag a = 2) := by
    change (Flags.sub .d (s.regs.rax &&& 0xffffffff) 2 s.flags).zf = _
    rw [h.value,compare2]
  have step := scalarStep (s := s) 19 (by decide) image h.pc h.running code
    targets.lookup targets.stream targets.reset (fun neq => False.elim ((by decide : 19 ≠ 123) neq))
    (scalarStep (s := u) 22 (by decide) image rfl h.running code
      targets.lookup targets.stream targets.reset (fun neq => False.elim ((by decide : 22 ≠ 123) neq)) (.stop v))
  by_cases two : tag a = 2
  · refine ⟨v,by rw [routeTrace,if_pos two,List.append_nil]; exact step,
      ⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,h.state,h.arg,h.base,h.refPtr,h.stack⟩,?_⟩
    change addr p.entry (if u.flags.zf then 29 else 24) = _
    simp [flag,two,p]
  have pc : v.rip = addr p.entry 24 := by
    change addr p.entry (if u.flags.zf then 29 else 24) = _
    simp [flag,two]
  let w := scalar p.entry v 24
  let t := scalar p.entry w 27
  have eq : w.flags.zf = decide (tag a = 7) := by
    change (Flags.sub .d (s.regs.rax &&& 0xffffffff) 7 v.flags).zf = _
    rw [h.value,compare7]
  have step2 := scalarStep (s := v) 24 (by decide) image pc h.running code
    targets.lookup targets.stream targets.reset (fun neq => False.elim ((by decide : 24 ≠ 123) neq))
    (scalarStep (s := w) 27 (by decide) image rfl h.running code
      targets.lookup targets.stream targets.reset (fun neq => False.elim ((by decide : 27 ≠ 123) neq)) (.stop t))
  refine ⟨t,by rw [routeTrace,if_neg two]; exact step.append step2,
    ⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,h.state,h.arg,h.base,h.refPtr,h.stack⟩,?_⟩
  change addr p.entry (if !w.flags.zf then 115 else 29) = _
  by_cases q : tag a = 7 <;> simp [eq,two,q,p]

end Quic.RefAcked.X86_64
