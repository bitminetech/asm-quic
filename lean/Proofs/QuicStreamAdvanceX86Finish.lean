import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceX86Record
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

def finishTrace (p : Buffers) (k : Nat) (fin : Bool) (pos written : Nat) : List Event :=
  if fin then
    if pos < written then seenTrace p k ++ coveredTrace p k
    else seenTrace p k ++ (coveredTrace p k ++ recordTrace p k)
  else seenTrace p k

theorem finishLength (p : Buffers) (k : Nat) (fin : Bool) (pos written : Nat) :
    (finishTrace p k fin pos written).length ≤ 12 := by
  unfold finishTrace
  split <;> try split
  all_goals simp [seenTrace,coveredTrace,recordTrace,writeFlagsTrace]

theorem finishRun (e : Loaded l a) (ctl : Control a s) (pc : Located a s 170)
    (view : View (buffers a) (arena a s) m)
    (base : s.regs.rcx = streamPtr a) :
    let k := streamKey a
    ∃ t, Segment a d (finishTrace (buffers a) k (finSeen k m) (frontier k m).toNat
      (readLE m (writtenField k) 8)) s t ∧ Located a t 195 ∧
      Control a t ∧ View (buffers a) (arena a t) (finish k m) := by
  let p := buffers a
  obtain ⟨u,r1,pu,cu,mu,b⟩ := seen (d := d) e ctl pc view base
  have vu : View p (arena a u) m := by unfold arena;rw [mu];exact view
  dsimp only [finishTrace,finish]
  by_cases fin : finSeen (streamKey a) m = true
  · rw [if_pos fin] at pu
    rw [if_pos fin]
    obtain ⟨w,r2,pw,cw,mw,b'⟩ := covered (d := d) e cu pu vu b
    have vw : View p (arena a w) m := by unfold arena;rw [mw];exact vu
    by_cases below : (frontier (streamKey a) m).toNat < readLE m (writtenField (streamKey a)) 8
    · rw [if_pos below] at pw
      rw [if_pos below,if_neg (fun h => (Nat.not_le_of_lt below) h.2)]
      exact ⟨w,r1.append r2,pw,cw,vw⟩
    · rw [if_neg below] at pw
      rw [if_neg below,if_pos (And.intro fin (Nat.le_of_not_lt below))]
      obtain ⟨t,r3,pt,ct,vt⟩ := recordFin (d := d) e cw pw vw b'
      exact ⟨t,r1.append (r2.append r3),pt,ct,vt⟩
  · rw [if_neg fin] at pu
    rw [if_neg fin,if_neg (fun h => fin h.1)]
    exact ⟨u,r1,pu,cu,vu⟩

end Quic.StreamAdvance.X86_64
