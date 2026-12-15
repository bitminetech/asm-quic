import Proofs.QuicStreamAdvanceX86RemoveCode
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


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : Cpu}

abbrev streamKey (a : Invocation os) := offsetWord (bytes a.initial.mem) (buffers a)

theorem tableFit (a : Invocation os) : streamKey a + streamBytes ≤ (buffers a).extent :=
  slot_fit a.input.queue.slot

theorem request_fit (e : Loaded l a) :
    inside ((buffers a).stackRead os.profile) (nestedOffset (buffers a)) 16 :=
  stack_inside e.geometry (off := 24) (by decide) (by decide)

theorem request_aligned (e : Loaded l a) : (nestedOffset (buffers a)).toNat % 8 = 0 := by
  have g := e.geometry
  have h := frame_mod g e.stackAligned
  have valid := g.stackValid
  rw [stackRead_x86] at valid
  have eq := offset_nat valid (d := 24) (w := 16) (by dsimp; decide) (by decide)
  change (nestedOffset (buffers a)).toNat = (frame (buffers a)).toNat + 24 at eq
  rw [eq]
  omega

theorem remove_separate (e : Loaded l a) :
    (listBlock (buffers a) (streamKey a)).Disjoint ⟨nestedOffset (buffers a),16⟩ := by
  intro v state stack
  have sub := request_fit e
  exact e.geometry.stateApart ((buffers a).stackRead os.profile) (by simp) v
    (list_contains e.geometry (tableFit a) state)
    ⟨Nat.le_trans sub.1 stack.1, Nat.lt_of_lt_of_le stack.2 sub.2⟩

theorem no_remove_alias (e : Loaded l a) (srv : Services a d)
    {v : Address} (hit : (buffers a).stateRegion.Contains v) {j : Nat} (bound : j < 73) :
    v ≠ d.actualEntry + BitVec.ofNat 64 j := by
  intro eq
  exact e.geometry.separateRemove _ List.mem_cons_self _ hit (eq ▸ remove_contains e srv bound)

end Quic.StreamAdvance.X86_64
