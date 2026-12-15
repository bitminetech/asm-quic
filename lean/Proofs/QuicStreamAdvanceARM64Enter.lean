import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceARM64Args
import Expected.QuicStreamAdvanceARM64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveARM64Baseline


namespace Quic.StreamAdvance.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : State}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
variable {p : Buffers} {t : State} {m : Bytes} {i : Nat}

def callTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨pcAt p 76,4,[]⟩]

theorem callTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ callTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [callTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · apply siteBound g 76 (by decide)
    simp

theorem enter (e : Loaded l a) (srv : Services a d) (ctl : Control a s) (pc : Located a s 76)
    {u : Memory} (mem : s.mem = request (buffers a) u)
    (arg : reg s 0 = listPtr (buffers a) (streamKey a))
    (req : reg s 1 = nestedOffset (buffers a))
    (view : View (buffers a) (arena a s) m) :
    ∃ t, Segment a d (callTrace (buffers a) (streamKey a)) s t ∧
      RemovalReady a d t (RangesRemove.count m (ranges (streamKey a))) ∧ View (buffers a) (arena a t) m := by
  let p := buffers a
  have g := e.geometry
  have pos := removalAddress e srv
  let t := scalar s 19
  have path : Steps p.entry p.heapEntry (callTrace p (streamKey a)) s t :=
    scalarStep (s := s) ⟨19,by decide⟩ (ctl.image e) ctl.live pc trivial (.stop t)
  have ct : Control a t := by
    refine ctl.keep rfl rfl rfl rfl ?_ rfl
    intro j hi n29 n30
    change (s.regs.write 30 (s.pc+4)).read j = _
    simp [RegFile.read,RegFile.write,n30]
  have words := requestData e mem req
  refine ⟨t,Segment.straight path (callTraceSafe g (tableFit a)),
    ⟨ct,?_,?_,arg,req,words.1,words.2,?_⟩,view⟩
  · change s.pc + 708 = d.actualEntry
    rw [show s.pc = p.entry + 76 from pc, pos.1, BitVec.add_assoc];rfl
  · change s.pc + 4 = Remove.returnPC d
    rw [show s.pc = p.entry + 76 from pc, pos.2, BitVec.add_assoc];rfl
  · change ((s.mem.read8 (reg s 0)).zeroExtend 64).toNat = _
    rw [arg,BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
    exact countRead e view

end Quic.StreamAdvance.ARM64
