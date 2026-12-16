import Proofs.QuicRefAckedX86MarkCode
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


variable {d : Children l}

theorem MarkStart.admit (h : MarkStart a s) (e : Loaded l a) (z : MarkEnv a d)
    (f : FlagSlot (buffers a) (answer a)) :
    Nonempty (StreamResetAcked.X86_64.LoadedEntry (markOS os) (markLoad (d.load .reset)) s) := by
  let p := buffers a
  have g := e.geometry
  have b := bound_calls e d
  have sp : s.regs.rsp = p.childSP os.profile := by rw [child_sp];exact h.sp
  have bytes : os.profile.stack = 8 := by cases os <;> rfl
  have stack := g.child_valid
  have area := g.child_area
  rw [bytes] at stack area
  have call : (markLoad (d.load .reset)).actualCall = p.entry + 110 := by
    have eq := b.call .reset
    cases os <;> exact eq
  refine ⟨⟨a.readable,a.writable,a.executable,
    ⟨h.running,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,
    ?_,2,mark_site d,mark_window e d,?_,h.apart e d f⟩⟩
  · rw [mark_entry];exact h.child z
  · rw [mark_entry,destination b];exact h.pc
  · rw [h.link];exact canonical_code e 115 (by decide)
  · rw [h.flags];exact f.aligned
  · rw [sp]
    have al := g.child_align (initial_align e)
    rw [bytes] at al;exact al
  · exact (congrArg Prod.fst h.fixed.1).trans e.directionClear
  · rw [h.flags];exact f.valid g
  · rw [sp];exact stack
  · rw [mark_entry];exact z.valid
  · rw [h.flags]
    exact fun _ hi => (e.readable _ (.inl (offset_in g.stateValid f.area hi))).1
  · rw [h.flags]
    exact fun _ hi => (e.writable _ (.inl (offset_in g.stateValid f.area hi))).1
  · rw [sp]
    exact fun _ hi => (e.readable _ (.inr (.inr (stack_in (offset_in g.write_valid area hi))))).1
  · rw [mark_entry]
    exact fun _ hi => (z.executable _ (address_inside _ z.valid hi)).1
  · rw [sp,h.flags]
    intro i j hi hj eq
    have hit := stack_in (offset_in g.write_valid area hi)
    rw [eq] at hit
    exact g.stateApart _ (offset_in g.stateValid f.area hj) hit
  · rw [mark_entry,h.flags]
    intro i j hi hj eq
    have hit := address_inside _ z.valid hi
    rw [eq] at hit
    exact z.state _ (offset_in g.stateValid f.area hj) hit
  · rw [mark_link,continuation_eq b];exact h.link
  · rw [call]
    intro i hi
    apply (e.codeExecutable _ ?_).1
    erw [BitVec.add_assoc,show (110 : Address) = BitVec.ofNat 64 110 by rfl,← BitVec.ofNat_add]
    exact address_inside _ g.codeValid (by change 110+i < (p.code os.profile).size; rw [code_size];omega)

end Quic.RefAcked.X86_64
