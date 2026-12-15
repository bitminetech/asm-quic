import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceX86DrainLog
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

theorem absorb (e : Loaded l a) (srv : Services a d) (rs : List Interval)
    (ctl : Control a s) (pc : Located a s 19)
    (view : View (buffers a) (arena a s) m)
    (shape : pending (streamKey a) m = rs) (size : rs.length ≤ 6) :
    let k := streamKey a
    let p := buffers a
    ∃ t es, Segment a d es s t ∧ DrainLog os.profile p k rs (frontier k m) es ∧
      Located a t 99 ∧ Control a t ∧ View p (arena a t) (drained k m) := by
  let k := streamKey a
  let p := buffers a
  induction rs generalizing s m with
  | nil =>
    obtain ⟨t,path,pt,ct,mt,_⟩ := testCount (d := d) e ctl pc view
    rw [← size_pending,shape,List.length_nil,if_pos rfl] at pt
    refine ⟨t,_,path,?_,pt,ct,?_⟩
    · rw [DrainLog]
    · unfold drained arena
      rw [mt,shape,consume];exact view
  | cons r rs ih =>
    have cnt : RangesRemove.count m (ranges (streamKey a)) = rs.length+1 := by
      rw [← size_pending,shape,List.length_cons]
    obtain ⟨u,run1,pu,cu,mu,base⟩ := testCount (d := d) e ctl pc view
    rw [cnt,if_neg (Nat.succ_ne_zero _)] at pu
    have vu : View p (arena a u) m := by unfold arena; rw [mu];exact view
    obtain ⟨w,run2,pw,cw,mw,b,word⟩ :=
      testGap (d := d) e cu pu vu base shape
    have vw : View p (arena a w) m := by unfold arena;rw [mw];exact vu
    by_cases gap : (frontier (streamKey a) m).toNat < r.start.toNat
    · rw [if_pos gap] at pw
      refine ⟨w,_,run1.append run2,?_,pw,cw,?_⟩
      · rw [DrainLog,if_pos gap]
      · have leave : ¬ r.start ≤ frontier (streamKey a) m := by bv_omega
        unfold drained
        rw [shape,consume,if_neg leave];exact vw
    rw [if_neg gap] at pw
    have take : r.start ≤ frontier (streamKey a) m := by bv_omega
    let f := frontier (streamKey a) m
    let v := if f ≤ r.stop then r.stop else f
    obtain ⟨y,es,run3,log,py,cy,vy⟩ :=
      popHead e srv cw pw vw b shape word
    have hi : RangesRemove.count m (ranges (streamKey a)) ≤ 6 := by rw [cnt];exact size
    have rest := pop_pending v shape hi
    obtain ⟨t,tail,run4,log',pt,ct,vt⟩ := ih cy py vy rest (by simp at size;omega)
    rw [pop_frontier] at log'
    refine ⟨t,_,run1.append (run2.append (run3.append run4)),?_,pt,ct,?_⟩
    · rw [DrainLog,if_neg gap]
      exact ⟨es,tail,log,log',rfl⟩
    · unfold drained at vt ⊢
      rw [shape,consume,if_pos take]
      rw [pop_frontier,rest] at vt
      exact vt

end Quic.StreamAdvance.X86_64
