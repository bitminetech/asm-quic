import Proofs.QuicStreamAdvanceX86Support
import Expected.QuicStreamAdvanceX86Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveX86Baseline


namespace Quic.StreamAdvance.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace R
export Quic.RangesRemove.X86_64 (OS HasImage LoadedEntry CallEntry callTrace count index capacity Traced)
end R

variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : Cpu}

theorem remove_pos (e : Loaded l a) (srv : Services a d) :
    d.actualCall = l.actualEntry + 92 ∧
    d.actualEntry = (buffers a).rangesPC os.profile ∧
    Remove.returnPC d = l.actualEntry + 97 := by
  have base : l.actualEntry = (buffers a).entry := by change _ = a.caller.actualEntry;rw [e.caller]
  have target : removeLoad l d := e.caller ▸ srv.linked
  have pos := remove_positions e.incoming.1 target base
  rw [base]
  cases os <;> exact pos

theorem removeLink (e : Loaded l a) (srv : Services a d) (mem : MemoryFrame (allowed os (buffers a)) a.initial.mem s.mem) :
    Remove.Linked os.profile d s.mem.read (listBlock (buffers a)
      (offsetWord (bytes a.initial.mem) (buffers a))) := by
  have base : l.actualEntry = (buffers a).entry := by change _ = a.caller.actualEntry;rw [e.caller]
  have target : removeLoad l d := e.caller ▸ srv.linked
  apply remove_link e.geometry (slot_fit a.input.queue.slot) e.incoming.1 target base
  apply remove_window
  have initial : readsImage a.initial.mem.read (buffers a).entry x86Image := by
    simpa [buffers, e.caller] using e.wrapperImage
  have img := mem.image initial (wrapper_outside e.geometry)
  cases os <;> exact img

def removeOS : OS → R.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

theorem remove_contains (e : Loaded l a) (srv : Services a d) {i : Nat}
    (bound : i < 73) :
    ((buffers a).removal os.profile).Contains (d.actualEntry + BitVec.ofNat 64 i) := by
  rw [(remove_pos e srv).2.1]
  exact address_inside _ e.geometry.removeValid (by cases os <;> exact bound)

theorem remove_outside (e : Loaded l a) (srv : Services a d) {i : Nat} (bound : i < 73) :
    ¬ allowed os (buffers a) (d.actualEntry + BitVec.ofNat 64 i) := by
  have mem := remove_contains e srv bound
  rintro (state | stack)
  · exact e.geometry.separateRemove _ List.mem_cons_self _ state mem
  · exact e.geometry.separateRemove ((buffers a).stackRead os.profile) (by simp) _
      (write_is_readable_stack os _ _ stack) mem

theorem remove_code (e : Loaded l a) (srv : Services a d) (mem : MemoryFrame (allowed os (buffers a)) a.initial.mem s.mem) :
    R.HasImage d.actualEntry s.mem := by
  intro i hi
  exact (mem _ (remove_outside e srv hi)).trans (srv.code i hi)

end Quic.StreamAdvance.X86_64
