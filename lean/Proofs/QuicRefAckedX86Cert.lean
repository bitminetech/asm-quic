import Expected.QuicRefAckedX86FindRun
import Proofs.QuicRefAckedX86Code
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

theorem find_entry (l : Load os.profile) : (findLoad l).actualEntry = l.actualEntry := by
  cases os <;> rfl

theorem find_link (l : Load os.profile) :
    (findLoad l).actualCall + 5 = continuation l := by
  cases os <;> rfl

theorem FindStart.site (h : FindStart a s) (e : Loaded l a) (z : FindEnv a d) :
    RefStream.Registered.Linked (findOS os).profile (findLoad (d.load .find)) s.mem.read := by
  have link := h.linked (d := d) e
  cases os <;> exact link

theorem FindStart.layout (h : FindStart a s) (e : Loaded l a) :
    let x := RefStream.X86_64.input s
    ∃ layout : RefStream.Layout s.regs.rdi x.refOffset x.table x.count,
      layout.stateSize = RefStream.X86_64.stateSize s := by
  intro x
  have eq : Corresponds x a.input.key := h.matchesKey e
  rw [eq.offset,eq.table,eq.count,h.size e,h.state]
  exact ⟨a.input.layout,a.input.extent⟩

theorem initial_align (e : Loaded l a) :
    (buffers a).sp.toNat % 16 = os.profile.stack := by
  rw [show os.profile.stack = 8 by cases os <;> rfl]
  exact e.stackAligned

theorem FindStart.arg_align (h : FindStart a s) (e : Loaded l a) :
    s.regs.rdx.toNat % 8 = 0 := by
  rw [h.out]
  exact e.geometry.arg_align (initial_align e)

theorem FindStart.stack_align (h : FindStart a s) (e : Loaded l a) :
    s.regs.rsp.toNat % 16 = 8 := by
  have align := e.geometry.child_align (initial_align e)
  rw [child_sp,show os.profile.stack = 8 by cases os <;> rfl] at align
  rw [h.sp]
  exact align

theorem FindStart.outCode (h : FindStart a s) (e : Loaded l a) (z : FindEnv a d) :
    ∀ i j, i < 63 → j < 8 →
      (findLoad (d.load .find)).actualEntry + BitVec.ofNat 64 i ≠
        s.regs.rdx + BitVec.ofNat 64 j := by
  intro i j hi hj
  rw [find_entry,h.out]
  intro eq
  have hit := address_inside _ z.valid hi
  rw [eq] at hit
  exact e.geometry.output_separate z.stack _ (e.geometry.output_byte hj) hit

end Quic.RefAcked.X86_64
