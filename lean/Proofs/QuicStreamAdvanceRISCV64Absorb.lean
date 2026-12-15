import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64DrainLog
import Expected.QuicStreamAdvanceRISCV64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveRISCV64Baseline


noncomputable section
namespace Quic.StreamAdvance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

open Quic.RISCV64.WordRAM

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {a : Invocation} {l d : Load .linuxRV} {s : RAMMachine}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
variable {p : Buffers} {t : RAMMachine} {m : Bytes} {i : Nat}

theorem absorb (e : Loaded l a) (srv : Services a d) (rs : List Interval)
    (ctl : Control a s) (pc : Located a s 14) (av : Scratch s)
    (view : View (buffers a) (arena a s) m)
    (shape : pending (streamKey a) m = rs) (size : rs.length ≤ 6) :
    let k := streamKey a
    let p := buffers a
    ∃ t es, Segment a d es s t ∧ DrainLog .linuxRV p k rs (frontier k m) es ∧
      Located a t 68 ∧ Control a t ∧ Scratch t ∧ View p (arena a t) (drained k m) := by
  let k := streamKey a
  let p := buffers a
  induction rs generalizing s m with
  | nil =>
    obtain ⟨t,path,pt,ct,atT,mt,_⟩ := testCount (d := d) e ctl pc av view
    rw [← size_pending,shape,List.length_nil,if_pos rfl] at pt
    refine ⟨t,_,path,?_,pt,ct,atT,?_⟩
    · rw [DrainLog]
    · unfold drained arena
      rw [mt,shape,consume];exact view
  | cons r rs ih =>
    have cnt : RangesRemove.count m (ranges (streamKey a)) = rs.length+1 := by
      rw [← size_pending,shape,List.length_cons]
    obtain ⟨u,run1,pu,cu,avU,mu,base⟩ := testCount (d := d) e ctl pc av view
    rw [cnt,if_neg (Nat.succ_ne_zero _)] at pu
    have vu : View p (arena a u) m := by unfold arena; rw [mu];exact view
    obtain ⟨w,run2,pw,cw,avW,mw,b,last,word⟩ :=
      testGap (d := d) e cu pu avU vu base shape
    have vw : View p (arena a w) m := by unfold arena;rw [mw];exact vu
    by_cases gap : (frontier (streamKey a) m).toNat < r.start.toNat
    · rw [if_pos gap] at pw
      refine ⟨w,_,run1.append run2,?_,pw,cw,avW,?_⟩
      · rw [DrainLog,if_pos gap]
      · have leave : ¬ r.start ≤ frontier (streamKey a) m := by bv_omega
        unfold drained
        rw [shape,consume,if_neg leave];exact vw
    rw [if_neg gap] at pw
    have take : r.start ≤ frontier (streamKey a) m := by bv_omega
    let f := frontier (streamKey a) m
    let v := if f ≤ r.stop then r.stop else f
    obtain ⟨y,es,run3,log,py,cy,avY,vy⟩ :=
      popHead e srv cw pw avW vw b shape last word
    have hi : RangesRemove.count m (ranges (streamKey a)) ≤ 6 := by rw [cnt];exact size
    have rest := pop_pending v shape hi
    obtain ⟨t,tail,run4,log',pt,ct,atT,vt⟩ := ih cy py avY vy rest (by simp at size;omega)
    rw [pop_frontier] at log'
    refine ⟨t,_,run1.append (run2.append (run3.append run4)),?_,pt,ct,atT,?_⟩
    · rw [DrainLog,if_neg gap]
      exact ⟨es,tail,log,log',rfl⟩
    · unfold drained at vt ⊢
      rw [shape,consume,if_pos take]
      rw [pop_frontier,rest] at vt
      exact vt

end Quic.StreamAdvance.RISCV64
