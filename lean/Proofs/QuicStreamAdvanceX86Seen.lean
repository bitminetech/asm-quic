import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceX86FinOp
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
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : Cpu}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
open Quic.HeapFree.X86_64 (ambient preserved)
variable {p : Buffers} {t : Cpu} {m : Bytes} {i : Nat}

def seenTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨addr p.entry 170,8,[(.read,streamAddress p k + 200,8)]⟩,
   ⟨addr p.entry 178,2,[]⟩]

theorem seenTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ seenTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [seenTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · apply siteBound g 170 8 (by decide) (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 200 8 (by decide) (by decide))
  · apply siteBound g 178 2 (by decide) (by decide)
    simp

theorem seen (e : Loaded l a) (ctl : Control a s) (pc : Located a s 170)
    (view : View (buffers a) (arena a s) m) (base : s.regs.rcx = streamPtr a) :
    ∃ t, Segment a d (seenTrace (buffers a) (streamKey a)) s t ∧
      Located a t (if finSeen (streamKey a) m = true then 180 else 195) ∧
      Control a t ∧ bytes t.mem = bytes s.mem ∧ t.regs.rcx = streamPtr a := by
  let p := buffers a
  let k := streamKey a
  have safe := seenTraceSafe e.geometry (tableFit a)
  let u := scalar p.entry s 170
  let t := scalar p.entry u 178
  have flag : u.flags.sf = finSeen k m := by
    change (Quic.HeapFree.X86_64.cmp s .q (s.mem.readSize .q (s.regs.rcx+200)) 0).flags.sf = _
    rw [sign_flag,base]
    exact congrArg (fun x : Address => x.getLsbD 63) (readField e view 200 (by decide))
  have path : Steps p.entry p.heapEntry (seenTrace p k) s t := by
    have exec := simpleStep (t := t) e ctl pc (by decide) (by decide)
      (scalarStep (s := u) 178 (by decide) (ctl.image e) rfl ctl.live (canonical_code e)
        (by intro h;contradiction) (by intro h;contradiction) (.stop t))
    simpa only [seenTrace,observe,base] using exec
  refine ⟨t,Segment.straight path safe,?_,ctl.keep rfl rfl (fun _ _ => rfl) rfl rfl,rfl,base⟩
  change addr p.entry (if !u.flags.sf then 195 else 180) =
    addr p.entry (if finSeen k m = true then 180 else 195)
  rw [flag];cases finSeen k m <;> rfl

end Quic.StreamAdvance.X86_64
