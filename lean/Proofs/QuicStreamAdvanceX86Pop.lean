import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceX86Back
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

def popTrace (p : Buffers) (k : Nat) (f stop : Address) (es : List Event) : List Event :=
  selectTrace p k ++ (bumpTrace p k ++
    (argTrace p k ++ (callTrace p k ++ (es ++ backTrace p k))))

theorem popTraceBound (p : Buffers) (k : Nat) (f stop : Address) {es : List Event}
    (bound : es.length ≤ 74) : (popTrace p k f stop es).length ≤ 90 := by
  simp only [popTrace,selectTrace,bumpTrace,argTrace,callTrace,backTrace,
    List.length_append,List.length_cons,List.length_nil]
  omega

theorem popHead (e : Loaded l a) (srv : Services a d) (ctl : Control a s) (pc : Located a s 46)
    (view : View (buffers a) (arena a s) m)
    (base : s.regs.rcx = streamPtr a)
    {r : Interval} {rs : List Interval} (shape : pending (streamKey a) m = r :: rs)
    (val : s.regs.rax = frontier (streamKey a) m) :
    let p := buffers a
    let k := streamKey a
    let f := frontier k m
    let v := if f ≤ r.stop then r.stop else f
    ∃ t es, Segment a d (popTrace p k f r.stop es) s t ∧
      DeleteLog os.profile p k (rs.length+1) es ∧ Located a t 19 ∧
      Control a t ∧ View p (arena a t) (pop k m v) := by
  let p := buffers a
  let k := streamKey a
  let f := frontier k m
  let v := if f ≤ r.stop then r.stop else f
  let b := (bump k v).apply m
  obtain ⟨s1,h1,p1,c1,m1,ptr,word⟩ := selectEnd (d := d) e ctl pc view base shape val
  have v1 : View p (arena a s1) m := by unfold arena;rw [m1];exact view
  obtain ⟨s2,h2,p2,c2,v2,ptr'⟩ := writeEnd (d := d) e c1 p1 v1 ptr word
  obtain ⟨s3,h3,p3,c3,m3,arg,req⟩ := prepare (d := d) e c2 p2 ptr'
  have v3 : View p (arena a s3) b := by
    unfold arena;rw [m3];exact (requestView e.geometry _).trans v2
  obtain ⟨s4,h4,ready,v4⟩ := enter e srv c3 p3 m3 arg req v3
  obtain ⟨s5,es,h5,log,p5,c5,m5⟩ := eraseHead e srv ready
  obtain ⟨t,h6,pt,ct,mt⟩ := back e srv c5 p5
  have size : RangesRemove.count b (ranges k) = rs.length + 1 := by
    unfold b k
    rw [count_bump,← size_pending,shape,List.length_cons]
  rw [size] at log
  refine ⟨t,es,h1.append (h2.append (h3.append (h4.append (h5.append h6)))),
    log,pt,ct,?_⟩
  unfold arena
  rw [mt,m5]
  exact v4.remove (tableFit a)

end Quic.StreamAdvance.X86_64
