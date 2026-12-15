import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64Boundary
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

def probeTrace (p : Buffers) (k off : Nat) :=
  inspectTrace p k ++ (sizeTrace p k off ++ compareTrace p k)

theorem probe (e : Loaded l a) (ctl : Control a s) (pc : Located a s 68)
    (view : View (buffers a) (arena a s) m)
    {h : Heap m (buffers a).extent} {off : Nat} {rest : List Nat}
    (q : Queue h (streamKey a) (off :: rest)) :
    ∃ t, Segment a d (probeTrace (buffers a) (streamKey a) off) s t ∧
      Located a t (if (frontier (streamKey a) m).toNat < boundary (streamKey a) m off then 132 else 102) ∧
      Control a t ∧ bytes a t = bytes a s ∧
      HasWord t 5 (streamPtr a) ∧
      HasWord t 6 (BitVec.ofNat 64 off) ∧
      HasWord t 10 (buffers a).state ∧
      HasWord t 7 (chunkPtr (buffers a) off) ∧
      HasWord t 12 (BitVec.ofNat 64 (boundary (streamKey a) m off)) := by
  let p := buffers a
  obtain ⟨pos,fit,align⟩ := StreamDrop.chain_payload_bounds q.chain (off := off) (by simp)
  have small := boundarySmall q
  obtain ⟨u,path,pu,cu,mu,base,head⟩ :=
    inspectHead (d := d) e ctl pc view (StreamDrop.chain_cons_head q.chain).1
  rw [if_neg (Nat.ne_of_gt pos)] at pu
  have vu : View p (arena a u) m := by unfold arena;rw [mu];exact view
  obtain ⟨w,run,pw,cw,mw,b,r,state,ptr,sum,ack⟩ :=
    measure (d := d) e cu pu vu q.length_fits align base head
  obtain ⟨t,test,pt,ct,mt,regs⟩ := checkBoundary (d := d) e cw pw b r state ptr sum ack
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at pt
  exact ⟨t,path.append (run.append test),pt,ct,mt.trans (mw.trans mu),regs⟩

end Quic.StreamAdvance.RISCV64
