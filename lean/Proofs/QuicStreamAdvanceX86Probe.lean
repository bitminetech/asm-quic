import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceX86Measure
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

def probeTrace (p : Buffers) (k off : Nat) :=
  inspectTrace p k ++ sizeTrace p k off

theorem probe (e : Loaded l a) (ctl : Control a s) (pc : Located a s 99)
    (view : View (buffers a) (arena a s) m)
    {h : Heap m (buffers a).extent} {off : Nat} {rest : List Nat}
    (q : Queue h (streamKey a) (off :: rest)) :
    ∃ t, Segment a d (probeTrace (buffers a) (streamKey a) off) s t ∧
      Located a t (if (frontier (streamKey a) m).toNat < boundary (streamKey a) m off then 170 else 132) ∧
      Control a t ∧ bytes t.mem = bytes s.mem ∧
      t.regs.rcx = streamPtr a ∧
      t.regs.rdx = BitVec.ofNat 64 off ∧
      t.regs.rdi = (buffers a).state ∧
      t.regs.rax = BitVec.ofNat 64 (boundary (streamKey a) m off) := by
  let p := buffers a
  obtain ⟨pos,fit,align⟩ := StreamDrop.chain_payload_bounds q.chain (off := off) (by simp)
  have small := boundarySmall q
  obtain ⟨u,path,pu,cu,mu,base,head⟩ :=
    inspectHead (d := d) e ctl pc view (StreamDrop.chain_cons_head q.chain).1
  rw [if_neg (Nat.ne_of_gt pos)] at pu
  have vu : View p (arena a u) m := by unfold arena;rw [mu];exact view
  obtain ⟨w,run,pw,cw,mw,b,r,state,sum⟩ :=
    measure (d := d) e cu pu vu q.length_fits small base head
  exact ⟨w,path.append run,pw,cw,mw.trans mu,b,r,state,sum⟩

end Quic.StreamAdvance.X86_64
