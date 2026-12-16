import Expected.QuicRefAckedARM64FindRun
import Proofs.QuicRefAckedARM64Code
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}




variable {d : Children l}

theorem find_entry (l : Load os.profile) : (findLoad l).actualEntry = l.actualEntry := by
  cases os <;> rfl

theorem find_link (l : Load os.profile) :
    (findLoad l).actualCall + 4 = continuation l := by
  cases os <;> rfl

theorem FindStart.site (h : FindStart a s) (e : Loaded l a) (z : FindEnv a d) :
    RefStream.Registered.Linked (findOS os).profile (findLoad (d.load .find)) s.mem.read8 := by
  have link := h.linked (d := d) e z
  cases os <;> exact link

theorem FindStart.layout (h : FindStart a s) (e : Loaded l a) :
    let x := RefStream.ARM64.input s
    ∃ layout : RefStream.Layout (RefStream.ARM64.state s) x.refOffset x.table x.count,
      layout.stateSize = RefStream.ARM64.stateSize s := by
  intro x
  have eq : Corresponds x a.input.key := h.matchesKey e
  have st : RefStream.ARM64.state s = (buffers a).state := h.state
  rw [eq.offset,eq.table,eq.count,h.size e,st]
  exact ⟨a.input.layout,a.input.extent⟩

theorem initial_align (e : Loaded l a) :
    (buffers a).sp.toNat % 16 = os.profile.stack := by
  rw [show os.profile.stack = 0 by cases os <;> rfl]
  exact e.stackAligned

theorem FindStart.arg_align (h : FindStart a s) (e : Loaded l a) :
    (RefStream.ARM64.output s).toNat % 8 = 0 := by
  rw [show RefStream.ARM64.output s = _ from h.out]
  exact e.geometry.arg_align (initial_align e)

theorem FindStart.stack_align (h : FindStart a s) (e : Loaded l a) :
    s.sp.toNat % 16 = 0 := by
  have align := e.geometry.child_align (initial_align e)
  rw [child_sp,show os.profile.stack = 0 by cases os <;> rfl] at align
  rw [h.sp]
  exact align

theorem FindStart.outCode (h : FindStart a s) (e : Loaded l a) (z : FindEnv a d) :
    ∀ i j, i < 84 → j < 8 →
      (findLoad (d.load .find)).actualEntry + BitVec.ofNat 64 i ≠
        RefStream.ARM64.output s + BitVec.ofNat 64 j := by
  intro i j hi hj
  rw [find_entry,show RefStream.ARM64.output s = _ from h.out]
  intro eq
  have hit := address_inside _ z.valid hi
  rw [eq] at hit
  exact e.geometry.output_separate z.stack _ (e.geometry.output_byte hj) hit

end Quic.RefAcked.ARM64
