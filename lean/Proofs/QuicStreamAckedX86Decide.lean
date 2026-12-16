import Proofs.QuicStreamAckedX86Cmp
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

structure Checkpoint (a : Invocation os) (s : Cpu) (r : Interval) (i : Nat) : Prop
    extends Working a s r where
  pc : Located a s i
  packet : Packed (buffers a) s.mem (input a).incoming 6

def decisionTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 98,4,[]⟩,⟨addr p.entry 102,2,[]⟩]

theorem decisionSafe (g : Geometry os.profile p) :
    ∀ ev ∈ decisionTrace p, allowed os.profile p ev := by
  intro ev mem
  simp only [decisionTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · apply siteBound g 98 4 (by decide) (by decide); simp
  · apply siteBound g 102 2 (by decide) (by decide); simp

theorem decision_run (e : Loaded l a) (targets : Targets (buffers a)) {r : Interval} {v : Address}
    (h : Inserted a false s r v) :
    ∃ t, Steps (buffers a).entry (decisionTrace (buffers a)) s t ∧
      Checkpoint a t r (if v = 1 then 104 else 195) ∧
      arena a t = arena a s := by
  let p := buffers a
  let u := scalar p.entry s 98
  let t := scalar p.entry u 102
  have path := scalarStep (s := s) 98 (by decide) (h.image e) h.pc h.running
    (canonical_code e) targets.add targets.advance targets.lost
    (by intro bad; exact False.elim ((by decide : (98 : Nat) ≠ 222) bad))
    (scalarStep (s := u) 102 (by decide) (h.image e) rfl h.running
      (canonical_code e) targets.add targets.advance targets.lost
      (by intro bad; exact False.elim ((by decide : (102 : Nat) ≠ 222) bad)) (.stop t))
  refine ⟨t,path,⟨⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,h.ptr,h.start,h.stop,h.list⟩,
    ?_,h.packet⟩,rfl⟩
  have eq : u.flags.zf = decide (v = 1) := by
    exact (Quic.HeapFree.X86_64.comparison_zero s s.regs.rax 1).trans (by rw [h.code])
  change addr p.entry (if !u.flags.zf then 195 else 104) = _
  simp [Located,p,eq]

end Quic.StreamAcked.X86_64
