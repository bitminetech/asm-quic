import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64QLog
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

theorem runQueue (e : Loaded l a) {u : Bytes} {q released : List Nat}
    {h : Heap m (buffers a).extent} {k : Heap u (buffers a).extent}
    (path : Path (buffers a).extent (streamKey a) h q released k)
    (ctl : Control a s) (pc : Located a s 68)
    (view : View (buffers a) (arena a s) m) :
    ∃ t es, Segment a d es s t ∧ QueueLog (buffers a) (streamKey a) h q released es ∧
      Located a t 132 ∧ Control a t ∧ View (buffers a) (arena a t) u ∧
      HasWord t 5 (streamPtr a) := by
  let p := buffers a
  induction path generalizing s with
  | @stop m h q queue blocked =>
    cases q with
    | nil =>
      have head : readLE m (headField (streamKey a)) 8 = 0 := queue.chain.head
      obtain ⟨t,run,pt,ct,mt,base,_⟩ := inspectHead (d := d) e ctl pc view head
      rw [if_pos rfl] at pt
      refine ⟨t,_,run,.stop,pt,ct,?_,base⟩
      unfold arena;rw [mt];exact view
    | cons off rest =>
      obtain ⟨t,run,pt,ct,mt,base,_⟩ := probe (d := d) e ctl pc view queue
      rw [if_pos (blocked off rest rfl)] at pt
      refine ⟨t,_,run,.stop,pt,ct,?_,base⟩
      unfold arena;rw [mt];exact view
  | @step m u h off rest released b k queue done pick more ih =>
    obtain ⟨s1,h1,p1,c1,m1,base,head,state,ptr,sum⟩ := probe (d := d) e ctl pc view queue
    rw [if_neg (Nat.not_lt_of_ge done)] at p1
    have v1 : View p (arena a s1) m := by unfold arena;rw [m1];exact view
    obtain ⟨s2,h2,p2,c2,b2,v2⟩ :=
      removeChunk (d := d) e c1 p1 v1 queue ⟨base,head,state⟩ ptr sum
    have small : off < 2^64 := by
      have value := StreamDrop.readLE_bound m (headField (streamKey a)) 8
      rw [(StreamDrop.chain_cons_head queue.chain).1] at value
      exact value
    obtain ⟨s3,h3,ready,v3⟩ := heapLoan (d := d) e c2 p2 v2 b2 small
    let detached := (unlink_edit (streamKey a) off m rest).heap h queue.slot
    obtain ⟨s4,h4,p4,c4,v4⟩ := releaseChunk (d := d) e ready detached v3 pick
    obtain ⟨s5,h5,p5,c5,m5⟩ := rotate (d := d) e c4 p4
    have v5 : View p (arena a s5) (Quic.HeapFree.after detached off) := by
      unfold arena;rw [m5];exact v4
    obtain ⟨t,es,run,log,pt,ct,vt⟩ := ih c5 p5 v5
    exact ⟨t,_,(h1.append (h2.append (h3.append (h4.append h5)))).append run,
      .step queue pick log,pt,ct,vt⟩

end Quic.StreamAdvance.RISCV64
